#!/usr/bin/env python3
"""
Saves the new items of the feeds in an OPML file as full articles, e.g., for feeds.opml, in rss2md_feeds_YYYYMMDDHHmm.md and .html, reading pages with my Firefox cookies, so my subscriptions apply.
Install: pip install feedparser requests trafilatura markdown-it-py tqdm. Run: python rss2md.py feeds.opml
The outputs and the saved items go to ~/.local/state/rss2md, the latter to feeds.seen.json, whose settings set the look of both outputs, where null and "system" keep the viewer's choice:
text_px, chars_per_line, sidebar_px, theme ("light" or "dark") and accent (e.g., "#c05050").
There too, output_folder sets where the outputs go (e.g., "~/Documents/rss"), and new_tab whether the .html opens links in new tabs. The outputs, which say so when nothing is new, are printed as click-to-open links.
Clicking a heading folds its folder, feed or entry, and viewers that apply CSS (e.g., VS Code) show the contents as a sidebar (on phones, behind a button).
Where scripts run (i.e., the .html, and VS Code with its preview security set to "Disable"), one can drag the sidebar's edge and use these keys:
q and w for the previous and next entry, a and s for feeds, 3 and 4 for folders (q, a and 3 unfold what they reach), 1 and 2 to scroll, e to fold the folder, r to fold the entry (w folds the entry it leaves, and its feed and folder once it leaves them, while fold_read, a setting, is true), d to open the page (in VS Code, d then Enter), and ` to show or hide the contents (shown at first on computers, hidden on phones) and Esc to hide them.
"""
import concurrent.futures, html, itertools, json, logging, os, pathlib, re, shutil, sqlite3, sys, tempfile, time, urllib.parse, xml.etree.ElementTree
import feedparser, lxml.html, markdown_it, requests, tqdm, tqdm.contrib.concurrent, trafilatura

# sites refuse the bare "Mozilla/5.0"
USER_AGENT = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:146.0) Gecko/20100101 Firefox/146.0'
# where Firefox keeps its profiles on Windows, macOS and Linux
FIREFOX_FOLDERS = (os.path.expandvars(r'%APPDATA%\Mozilla\Firefox\Profiles'), '~/Library/Application Support/Firefox/Profiles',
                   '~/.mozilla/firefox', '~/.config/mozilla/firefox', '~/snap/firefox/common/.mozilla/firefox')
# where the .seen.json files go
STATE_FOLDER = pathlib.Path('~/.local/state/rss2md').expanduser()
# the settings a new .seen.json file starts with
DEFAULT_SETTINGS = {'text_px': None, 'chars_per_line': 100, 'sidebar_px': 260, 'theme': 'system', 'accent': 'system', 'output_folder': '~/.local/state/rss2md', 'fold_read': True, 'new_tab': True}
# number of feeds and pages downloaded at once
DOWNLOAD_NUM = 16
# text length from which a feed's own article counts as full, so its page is not downloaded
FULL_TEXT_LENGTH = 1500
# addresses of the stand-in pictures that lazily loaded pages show first
LAZY_PICTURE = re.compile(r'^data:|blank|spacer|placeholder|lazy|1x1|pixel\.', re.I)
# decorative or tiny pictures, which get dropped
DECORATION = re.compile(r'\b(icons?|logos?|avatars?|emojis?|badges?|sprites?|spacer)\b|\.svg\b|(?<![\d.])1?\d\d(x|%2C)1?\d\d(?!\d)', re.I)
# layout of both outputs (plaintext aligns Hebrew to the right)
CSS = r"""<style>:root{--w:min(260px,35vw);--ac:var(--vscode-focusBorder,#5b6ee1);--line:color-mix(in srgb,currentColor 13%,#0000);color-scheme:light dark;overflow-anchor:none}@supports(color:AccentColor){:root{--ac:var(--vscode-focusBorder,AccentColor)}}body{--pad0:max(clamp(24px,3vw,56px),(100vw - var(--w) - var(--ch,100ch))/2);
padding:0 var(--pad,var(--pad0)) 0 calc(var(--w) + var(--pad,var(--pad0)))!important;max-width:none!important}img{max-width:100%;max-height:80vh;width:auto;height:auto;border-radius:4px}h2+hr,[hidden]{display:none!important}a{color:light-dark(color-mix(in oklab,var(--ac) 70%,#000),color-mix(in oklab,var(--ac) 60%,#fff));
text-decoration-color:color-mix(in srgb,currentColor 35%,#0000);text-underline-offset:2px}#toc{position:fixed;inset:0 auto 0 0;width:var(--w);overflow:auto;padding:.6em .5em;box-sizing:border-box;z-index:9;font:12.5px/1.75 system-ui,sans-serif;background:var(--vscode-sideBar-background,var(--side,Canvas));
border-right:1px solid var(--line)}#toc summary{cursor:pointer;white-space:nowrap}#toc summary::marker{color:color-mix(in srgb,currentColor 40%,#0000)}#toc summary a{display:inline;font-weight:600}#toc details details,#toc details>a{margin-left:.9em}#toc a{display:block;padding:0 .4em;border-radius:4px;white-space:nowrap;
overflow:hidden;text-overflow:ellipsis;text-align:left;text-decoration:none;color:inherit;cursor:pointer}#toc a:hover{background:color-mix(in srgb,var(--ac) 10%,#0000)}.cur{background:color-mix(in srgb,var(--ac) 17%,#0000)!important;color:color-mix(in oklab,var(--ac) 55%,CanvasText)!important}#grip{position:fixed;
inset:0 auto 0 calc(var(--w) - 5px);width:10px;cursor:col-resize;z-index:9}#grip:is(:hover,:active){background:linear-gradient(90deg,#0000 4px,var(--ac) 4px 6px,#0000 6px)}h1,h2,h3{border:0;cursor:pointer;font-family:system-ui,sans-serif}h1{font-size:1.5em;font-weight:650;margin:2.8em 0 .6em;padding:0 0 .3em;
border-bottom:2px solid var(--ac)}h2{font-size:1.25em;font-weight:600;margin:2em 0 .5em;padding:.25em .6em;border-left:3px solid var(--ac);border-radius:0 4px 4px 0;background:color-mix(in srgb,var(--ac) 7%,#0000)}h3{font-size:1.2em;font-weight:650;margin:.6em 0 .35em;padding:.15em 0 .15em .6em;
border-left:3px solid color-mix(in srgb,var(--ac) 60%,#0000);line-height:1.35}h3 a{text-decoration:none}h3 a:hover{text-decoration:underline}h3 a:focus{outline:2px solid var(--ac);outline-offset:2px}#toc::details-content{content-visibility:visible;display:block}#toc>summary{display:none}
summary:has(>:is(h1,h2,h3)){list-style:none}summary+hr{display:none}:is(h1,h2,summary>h3)::before,.folded::before{content:"\25BE ";font-size:.7em;opacity:.45}.folded::before,details:not([open])>summary>:is(h1,h2,h3)::before{content:"\25B8 "}hr{border:0;border-top:1px solid var(--line);margin:2.2em 0 0}blockquote{margin-left:0;
padding-left:1em;border-left:3px solid var(--line)}:is(p,li,td,th,h1,h2,h3,blockquote,figcaption){unicode-bidi:plaintext}table{display:block;overflow-x:auto}#menu{display:none;position:fixed;right:16px;bottom:16px;z-index:10;width:48px;height:48px;border:0;border-radius:50%;font-size:22px;color:#fff;background:var(--ac);box-shadow:0 2px 8px #0004;cursor:pointer}
@media(max-width:700px){body{--w:0px;--pad:12px;margin:0;overflow-wrap:break-word}#toc{width:min(300px,85vw);font-size:15px;line-height:2.4;transform:translateX(-100%);transition:transform .2s}#toc.open{transform:none;box-shadow:0 0 24px #0004}#grip{display:none}#menu{display:block}}
@media(min-width:701px){body:has(#toc.shut){--w:0px}#toc.shut,#toc.shut~#grip{display:none}#toc.shut~#menu{display:block}}</style>"""
# sidebar, folding and keys, where scripts run
JS = r"""<script>(()=>{const $=t=>document.createElement(t),Q=s=>[...document.querySelectorAll(s)],B=document.body,R=document.documentElement.style;Q("#toc,details:has(>summary>:is(h1,h2,h3))").forEach(d=>d.id?d.remove():d.replaceWith(...[...d.childNodes].flatMap(n=>n.tagName=="SUMMARY"?[...n.childNodes]:n)));
/* the folds of the .md become plain headings */const H=Q("h1,h2,h3"),N=$("nav"),G=$("div"),M=$("button"),P=[];N.id="toc";G.id="grip";M.id="menu";M.textContent="☰";M.onclick=()=>side();B.prepend(N,G,M);let f,e,pin,side=show=>{const m=matchMedia("(max-width:700px)").matches;show??=m!=N.classList.contains(m?"open":"shut");N.classList.toggle("open",m&&show);N.classList.toggle("shut",!m&&!show)},sync=()=>{let o=1,q=1,r=1;for(let x=H[0];x;x=x.nextElementSibling){const t=x.tagName;if(t=="H1")o=x.d.open,q=r=1;else if(t=="H2")q=x.d.open,r=1;else if(t=="H3")r=!x.f;
x.hidden=t!="H1"&&!(o&&(t=="H2"||q&&(t=="H3"||r)));x.classList.toggle("folded",t=="H3"?!!x.f:(t=="H1"||t=="H2")&&!x.d.open)}};G.onpointerdown=v=>{v.preventDefault();G.setPointerCapture(v.pointerId)};G.onpointermove=v=>G.hasPointerCapture(v.pointerId)&&R.setProperty("--w",Math.min(Math.max(120,v.clientX),innerWidth*.8)+"px");
for(const h of H){const a=$("a"),d=$("details"),s=$("summary");a.textContent=h.textContent;a.dir="auto";P.push([a,h]);/* no href: VS Code scrolls to top on href="#" */a.onclick=v=>{v.preventDefault();N.classList.remove("open");reveal(a,h)};h.onclick=v=>v.target.closest("a")||(h.tagName=="H3"?h.f=!h.f:d.open=!d.open,sync(),hl());
if(h.tagName=="H3"){e.append(a);continue}d.open=1;s.append(a);d.append(s);h.d=d;d.ontoggle=sync;h.tagName=="H2"?f.append(e=d):N.append(f=d)}N.querySelectorAll("details details").forEach(d=>d.firstChild.append(` (${d.children.length-1})`));
const y=p=>p?p[1].offsetParent?p[1].getBoundingClientRect().top:NaN:1e9,L=n=>P.filter(p=>p[1].tagName=="H"+n),E=L(3),F=L(2),D=L(1),vis=X=>X.filter(p=>p[1].offsetParent),cur=X=>{/* the heading at the window's top (lower at the page's end);
 a folder/feed there -> its first child */const L=X[0]?.[1].tagName,is=p=>p[1].tagName==L,v=vis(P),c=L!="H3"&&cur(E);if(c)return v.slice(0,v.indexOf(c)+1).findLast(is);
/* feed/folder of the current entry */const end=scrollY>0&&innerHeight+scrollY>=document.documentElement.scrollHeight-2,j=Math.max(0,pin&&Math.abs(scrollY-pin[1])<2?v.indexOf(pin[0]):v.findLastIndex(p=>y(p)<=(end?innerHeight/2:10)));const r=v.slice(j+1),k=r.findIndex(p=>p[1].tagName<=v[j]?.[1].tagName);
return v[j]?.[1].tagName<L?(k<0?r:r.slice(0,k)).find(is):v.slice(0,j+1).findLast(is)||v.find(is)},go=(X,d,read)=>{/* forward skips what is folded, back opens it */const v=d>0?vis(X):X,i=v.indexOf(cur(X)),p=d>0?v[i+1]:y(v[i])<-9?v[i]:v[i-1];if(p){if(read&&v[i]){v[i][1].f=1;for(let d=v[i][0].closest("details");d;d=d.parentElement.closest("details"))d.contains(p[0])||(d.open=false)}reveal(...p);pin=[p,scrollY];
hl()}},/* q: this entry's start, then the one before */reveal=(a,h)=>{h.f=0;for(let d=a.closest("details");d;d=d.parentElement.closest("details"))d.open=true;sync();h.scrollIntoView()},hl=()=>{N.querySelectorAll(".cur").forEach(a=>a.classList.remove("cur"));[E,F,D].forEach(X=>cur(X)?.[0].classList.add("cur"));
cur(E)?.[0].scrollIntoView({block:"nearest"})};addEventListener("scroll",hl);addEventListener("click",v=>v.target.closest("#toc,#menu")||N.classList.remove("open"));hl();addEventListener("keydown",v=>{const k=cur(E),a=k?.[1].querySelector("a"),h=4*(parseFloat(getComputedStyle(B).lineHeight)||24);
v.ctrlKey||v.metaKey||v.altKey||({"`":()=>side(),Escape:()=>side(false),q:()=>go(E,-1),w:()=>go(E,1,getComputedStyle(B).getPropertyValue("--fold-read")>0),a:()=>go(F,-1),s:()=>go(F,1),3:()=>go(D,-1),4:()=>go(D,1),1:()=>scrollBy(0,Math.min(0,Math.max(-h,y(k)))),2:()=>{const v=vis(P);scrollBy(0,Math.min(h,y(v[v.indexOf(k)+1])))},e:()=>{const d=cur(D)?.[0].closest("details");
if(d)d.open=!d.open},r:()=>{if(k){k[1].f=!k[1].f;sync();y(k)<0&&k[1].scrollIntoView();pin=[k,scrollY];hl()}},/* VS Code opens only real clicks */d:()=>a&&(B.classList.contains("vscode-body")?a.focus():a.click())})[v.key]?.()})})()</script>"""

def article_markdown(page: str | bytes, url: str, is_excerpt: bool) -> str:
    """:return: the article in a web page, or in a feed's or WordPress's HTML (i.e., an excerpt, which may be too short for trafilatura), as Markdown."""
    try: root = lxml.html.fromstring(page)
    except Exception: return ''
    for caption in root.iter('figcaption'): caption.tag = 'p'  # trafilatura drops captions
    for picture in root.iter('img'):  # lazy loading hides the address in data-src or srcset, and trafilatura keeps only addresses that look like picture files
        srcset = picture.get('data-srcset') or picture.get('srcset') or next((s.get('srcset') for s in next(picture.iterancestors('picture'), picture).iter('source') if s.get('srcset')), '')
        src = next((v for name in ('data-src', 'data-lazy-src', 'data-original', 'src') if (v := picture.get(name, '').strip()) and not (name == 'src' and LAZY_PICTURE.search(v))), '')
        src, alt = src or (srcset.split(',')[-1].split() or [''])[0], picture.get('alt'); picture.attrib.clear()
        if src: picture.set('src', urllib.parse.urljoin(url, src).replace('(', '%28').replace(')', '%29').replace(' ', '%20') + '#.jpg')
        if alt: picture.set('alt', alt)
    for media in list(root.iter('video', 'audio', 'iframe')):  # trafilatura drops media, so they become links
        src = urllib.parse.urljoin(url, media.get('src') or next((s.get('src') for s in media.iter('source') if s.get('src')), url))
        link, paragraph = lxml.html.Element('a', href=src), lxml.html.Element('p'); link.text, paragraph.tail = f'{media.tag}: {src}', media.tail
        paragraph.append(link); media.getparent().replace(media, paragraph)
    paragraph_key = lambda text: re.sub(r'\W+', '', re.sub(r'\]\([^)]*\)', '', text)).lower()[:40]  # recognizable both in the page and in the Markdown
    pictures = [(p.get('src'), p.get('alt', ''), [paragraph_key(q.text_content()) for q in p.xpath('following::p[position()<4]')]) for p in root.iter('img') if p.get('src')]
    # a page without an article is only menus and footers, while an excerpt too short for trafilatura is kept as its text and pictures
    excerpt = '\n\n'.join([html.escape(root.text_content().strip(), False)] + [f'![{alt}]({src})' for src, alt, _ in pictures]).strip() if is_excerpt else ''
    article = trafilatura.extract(root, url=url, output_format='markdown', include_images=True, include_links=True, include_tables=True,  # (it escapes "<")
                                  include_formatting=True, favor_recall=True) or excerpt
    lines = re.sub(r'^#{1,6}(?:[ \t]+|[ \t]*\n)(\S.*)$', r'**\1**', article, flags=re.M).split('\n')  # bold lines, so the only headings are ours
    # trafilatura keeps the page's line breaks, so a paragraph's key reads on into the lines after its first
    positions, kept = {k: i for i in reversed(range(len(lines))) if len(k := paragraph_key(' '.join(lines[i:i + 6]))) > 15}, set(re.findall(r'!\[[^\]]*\]\(([^)]*)\)', article))
    for src, alt, keys in pictures:  # trafilatura often drops pictures in figures, so they go back before the paragraph that follows them in the page
        if src not in kept and (i := next((positions[k] for k in keys if k in positions), None)) is not None: kept.add(src); lines[i] = f'\n![{alt}]({src})\n\n{lines[i]}'
    return re.sub(r'!\[[^\]]*\]\([^)]*\)', lambda image: '' if DECORATION.search(image[0]) else image[0], re.sub(r'\n{3,}', '\n\n', '\n'.join(lines))).replace('#.jpg)', ')')

def fullest_article(url: str, page: str | bytes, feed_html: str) -> str:
    """:return: the Markdown of the page's article or of the feed's, whichever is longer (runs in a worker process)."""
    logging.getLogger('trafilatura').setLevel(logging.CRITICAL)
    return max((article_markdown(source, url, source is feed_html) for source in (page, feed_html) if source), key=len, default='')

def main():
    opml_path = pathlib.Path(sys.argv[1]); seen_path = STATE_FOLDER / f'{opml_path.stem}.seen.json'
    state = json.loads(seen_path.read_text('utf-8')) if seen_path.exists() else {}
    settings, saved = DEFAULT_SETTINGS | state.get('settings', {}), state.get('feeds', {})  # saved: folder, then feed, then entry ids, newest first
    settings_css = (f'<style>:root{{--w:min({settings["sidebar_px"]}px,35vw);--ch:{settings["chars_per_line"]}ch' + ';--fold-read:1' * bool(settings['fold_read']) + (f';color-scheme:{settings["theme"]}' if settings['theme'] in ('light', 'dark') else '')
                    + (f';--ac:{settings["accent"]}' if settings['accent'] != 'system' else '') + '}' + (f'body{{font-size:{settings["text_px"]}px}}' if settings['text_px'] else '') + '</style>')
    seen = {entry_id for folder in saved.values() for ids in folder.values() for entry_id in ids}
    session = requests.Session(); session.headers['User-Agent'] = USER_AGENT
    for scheme in ('http://', 'https://'): session.mount(scheme, requests.adapters.HTTPAdapter(pool_maxsize=DOWNLOAD_NUM))
    download = lambda url: (response := session.get(url, timeout=15)).raise_for_status() or response
    entry_id = lambda entry: entry.get('id') or entry.get('link')
    if cookie_files := [path for folder in FIREFOX_FOLDERS for path in pathlib.Path(folder).expanduser().glob('*/cookies.sqlite')]:
        with tempfile.TemporaryDirectory() as copy_folder:  # Firefox locks its cookies, so they are read from a copy
            for path in max(cookie_files, key=os.path.getmtime).parent.glob('cookies.sqlite*'): shutil.copy(path, copy_folder)
            connection = sqlite3.connect(pathlib.Path(copy_folder, 'cookies.sqlite')); cookies = connection.execute('SELECT name, value, host, path FROM moz_cookies').fetchall(); connection.close()
        for name, value, host, path in cookies: session.cookies.set(name, value, domain=host, path=path)

    def new_entries(folder: str, feed: str, url: str) -> list:
        """:return: the feed's (folder, feed, entry) triples not saved before, newest first."""
        try: parsed = feedparser.parse(download(url).content)
        except Exception as error: tqdm.tqdm.write(f'{feed}: {error}'); return []
        for entry in parsed.entries: entry['wordpress'] = 'wordpress' in str(parsed.feed.get('generator_detail') or parsed.feed.get('generator') or '').lower()
        parsed.entries.sort(key=lambda entry: tuple(entry.get('published_parsed') or entry.get('updated_parsed') or ()), reverse=True)
        return [(folder or 'Feeds', feed, entry) for entry in parsed.entries if entry_id(entry) not in seen]
    def fetch_article(entry: dict) -> str | bytes:
        """:return: the article from WordPress's API, which is cleaner than the page, if it holds the article (Quanta's does not), else the page's HTML, or b'' for PDFs and the like."""
        url = entry.get('link', ''); slug = urllib.parse.urlsplit(url).path.rstrip('/').rsplit('/', 1)[-1]
        try: content = download(f'{urllib.parse.urljoin(url, "/")}wp-json/wp/v2/posts?slug={slug}&_fields=content').json()[0]['content']['rendered'] if entry['wordpress'] and slug else ''
        except Exception: content = ''
        if len(re.sub(r'<[^>]*>', '', content)) >= FULL_TEXT_LENGTH: return content
        try: response = download(url); return response.content if 'html' in response.headers.get('content-type', 'html') else b''
        except Exception: return b''

    feeds = [('' if outline.get('xmlUrl') else outline.get('text'), feed.get('text'), feed.get('xmlUrl'))
             for outline in xml.etree.ElementTree.parse(opml_path).find('body') for feed in outline.iter('outline') if feed.get('xmlUrl')]
    new = sum(tqdm.contrib.concurrent.thread_map(new_entries, *zip(*feeds), max_workers=DOWNLOAD_NUM, desc='Feeds'), [])
    links, feed_htmls = [entry.get('link', '') for *_, entry in new], [(entry.get('content') or [{}])[0].get('value') or entry.get('summary', '') for *_, entry in new]
    pages = tqdm.contrib.concurrent.thread_map(lambda entry, link, feed_html: fetch_article(entry) if link and len(re.sub(r'<[^>]*>', '', feed_html)) < FULL_TEXT_LENGTH else b'',
                                               [entry for *_, entry in new], links, feed_htmls, max_workers=DOWNLOAD_NUM, desc='Downloads')  # full-text feeds need none
    with concurrent.futures.ProcessPoolExecutor() as pool:  # extraction is the slow part, so it runs on every CPU core
        articles = list(tqdm.tqdm(pool.map(fullest_article, links, pages, feed_htmls, chunksize=4), total=len(new), desc='Articles'))
    slugs, contents, markdown = {}, [], []  # \x01, \x02 and \x03 mark where a fold, its heading and the fold end, and become <details> tags
    def add_heading(level: int, title: str, link: str = '', count: str = ''):
        """Adds a heading that opens a fold, and its line in the contents, which links to the anchor GitHub and VS Code give the heading."""
        slug = re.sub(r'[^\w\- ]', '', title.lower()).replace(' ', '-'); repeat = slugs[slug] = slugs.get(slug, -1) + 1; slug += f'-{repeat}' * bool(repeat)
        anchor = f'<a href="#{html.escape(slug)}" dir="auto">{html.escape(title)}</a>'; escaped = re.sub(r'([\\`*_\[\]#])', r'\\\1', html.escape(title, quote=False))
        contents.append(anchor if level == 3 else f'<details open><summary>{anchor}{count}</summary>')
        markdown.append(f'\n\x01\n\n{"#" * level} ' + (f'[{escaped}](<{link}>)' if link else escaped) + '\n\n\x02\n')
    for folder, folder_items in itertools.groupby(zip(new, articles), lambda item: item[0][0]):
        add_heading(1, folder)
        for feed, feed_items in itertools.groupby(folder_items, lambda item: item[0][1]):
            feed_items = list(feed_items); add_heading(2, feed, count=f' ({len(feed_items)})')
            for (*_, entry), article in feed_items:
                markdown.append('\n---\n'); add_heading(3, ' '.join((entry.get('title') or '(untitled)').split()), entry.get('link', ''))
                markdown.append(f'\n{f"*{date}*" if (date := entry.get("published")) else ""}\n\n{article}\n\n\x03\n')
            markdown.append('\n\x03\n'); contents.append('</details>')
        markdown.append('\n\x03\n'); contents.append('</details>')
    output_name = f'rss2md_{opml_path.stem}_{time.strftime("%Y%m%d%H%M")}'  # named after the OPML file, as its .seen.json is
    (output_folder := pathlib.Path(settings['output_folder']).expanduser()).mkdir(parents=True, exist_ok=True)
    outputs = [output_folder / (output_name + suffix) for suffix in ('.md', '.html')]
    parts = [f'**{output_name}**\n\n<details id="toc"><summary>Contents</summary>{"".join(contents)}</details>\n',
             *(part.translate({1: '<details open><summary>', 2: '</summary>', 3: '</details>'}) for part in markdown),
             f'\n<!-- layout and keys, for viewers that apply CSS and run scripts -->\n{CSS}{settings_css}\n{JS}\n'] if new else [f'**{output_name}**\n\nNo new items.\n']
    outputs[0].write_text(''.join(parts), 'utf-8')
    renderer = markdown_it.MarkdownIt('commonmark', {'html': True}).enable('table')  # the parts end in blank lines, so they render apart, which shows progress
    body = ''.join(map(renderer.render, tqdm.tqdm(parts, desc='Page'))).replace('<img ', '<img loading="lazy" ')
    outputs[1].write_text(f"<!doctype html><meta charset=utf-8><meta name=viewport content=\"width=device-width,initial-scale=1\">{'<base target=_blank>' * bool(settings['new_tab'])}<title>{output_name}</title><style>:root{{--side:light-dark(#f4f4f2,#1c1d21)}}"
                          "body{font:17px/1.65 system-ui,'Segoe UI',sans-serif;background:light-dark(#fcfcfb,#16171a);color:light-dark(#26282d,#d8d9dd)}"
                          f'pre{{overflow:auto;padding:.8em;border-radius:6px;background:var(--line)}}{"" if new else "body{display:grid;place-content:center;min-height:100vh;margin:0;text-align:center}"}</style>{body}', 'utf-8')
    for folder, feed, entry in reversed(new):  # newest first
        if entry_id(entry): saved.setdefault(folder, {}).setdefault(feed, []).insert(0, entry_id(entry))
    STATE_FOLDER.mkdir(parents=True, exist_ok=True); seen_path.write_text(json.dumps({'settings': settings, 'feeds': saved}, indent=1, ensure_ascii=False), 'utf-8')
    print(len(new), 'new items')
    for path in outputs:
        print(path.resolve().as_uri())  # terminals make file:// addresses clickable

if __name__ == '__main__':  # worker processes import this file, so main must not run then
    main()
