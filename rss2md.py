#!/usr/bin/env python3
"""
A very simple RSS "reader" which saves new articles (including their full contents) in fancy .md and .html files, both supporting light/dark modes, collapsible folders/feeds/items, resizable sidebar TOC, and keyboard shortcuts (r to mark as read, d to open an article and mark as read, shift+r to mark a feed/folder as read, e to collapse sections, t to switch between 1 and 3 pane views, y to change the auto-collapse/mark-as-read modes, ` to open the sidebar, 1/2 to scroll within an article, q/w move between articles, a/s between feeds, and 3/4 between folders).
Install: `pip install feedparser requests trafilatura markdown-it-py tqdm`
Run: `python rss2md.py feeds.opml`
Outputs can be found in: ~/.local/state/rss2md
The per-opml .json configuration file is also saved there, and it controls the following (where null/"system" are defaults):
text_px, chars_per_line, sidebar_px (the sidebar's widest), list_px (the entry list), theme ("light" or "dark"), accent (e.g., "#c05050"), output_folder (e.g., "~/Documents/rss"), new_tab (whether the .html opens links in new tabs), view (1 for one column, 2 for it and a sidebar of folders, feeds and entries, 3 for a sidebar of folders and feeds, a list of the chosen folder's or feed's entries (or all), and the chosen entry, or "dynamic" for 3, 2 or 1 by the window's width), and fold_read ("fold_previous": moving on by entry folds the entry left, and its feed and folder once left, "expand_current": only the current entry is unfolded, or "expanded", entries left or folded by hand count as read).
To open links in the background in Firefox, go to about:config and turn on browser.tabs.loadDivertedInBackground.
"""
import concurrent.futures, html, itertools, json, logging, os, pathlib, re, shutil, sqlite3, sys, tempfile, time, urllib.parse, xml.etree.ElementTree, feedparser, lxml.html, markdown_it, requests, tqdm, tqdm.contrib.concurrent, trafilatura

USER_AGENT = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:146.0) Gecko/20100101 Firefox/146.0'  # sites refuse the bare "Mozilla/5.0"
FIREFOX_FOLDERS = (os.path.expandvars(r'%APPDATA%\Mozilla\Firefox\Profiles'), '~/Library/Application Support/Firefox/Profiles', '~/.mozilla/firefox', '~/.config/mozilla/firefox', '~/snap/firefox/common/.mozilla/firefox')  # Windows, macOS, Linux
STATE_FOLDER = pathlib.Path('~/.local/state/rss2md').expanduser()  # where the .seen.json files go
DEFAULT_SETTINGS = {'text_px': None, 'chars_per_line': 100, 'sidebar_px': 220, 'list_px': 340, 'theme': 'system', 'accent': 'system', 'output_folder': '~/.local/state/rss2md', 'fold_read': 'fold_previous', 'view': 'dynamic', 'new_tab': True}  # the settings a new .seen.json file starts with
DOWNLOAD_NUM = 16  # number of feeds and pages downloaded at once
FULL_TEXT_LENGTH = 1500  # text length from which a feed's own article counts as full, so its page is not downloaded
LAZY_PICTURE = re.compile(r'^data:|blank|spacer|placeholder|lazy|1x1|pixel\.', re.I)  # addresses of the stand-in pictures that lazily loaded pages show first
DECORATION = re.compile(r'\b(icons?|logos?|avatars?|emojis?|badges?|sprites?|spacer)\b|\.svg\b|(?<![\d.])1?\d\d(x|%2C)1?\d\d(?!\d)', re.I)  # decorative or tiny pictures, which get dropped
CSS = r"""<style>/* layout: --w and --lw are the sidebar's and the list's widths, --x where the text starts, and the text is centered in the rest, at most --ch wide */
:root{--wmax:min(220px,22vw);--w:var(--wmax);--lw:min(340px,30vw);--ac:var(--vscode-focusBorder,#5b6ee1);--line:color-mix(in srgb,currentColor 13%,#0000);color-scheme:light dark;overflow-anchor:none}@supports(color:AccentColor){:root{--ac:var(--vscode-focusBorder,AccentColor)}}
body{--pad0:max(clamp(24px,3vw,56px),(100vw - var(--x,var(--w)) - var(--ch,100ch))/2);padding:0 var(--pad,var(--pad0)) 0 calc(var(--x,var(--w)) + var(--pad,var(--pad0)))!important;max-width:none!important}
img{max-width:100%;max-height:80vh;width:auto;height:auto;border-radius:4px}table{display:block;overflow-x:auto}blockquote{margin-left:0;padding-left:1em;border-left:3px solid var(--line)}hr{border:0;border-top:1px solid var(--line);margin:2.2em 0 0}
a{color:light-dark(color-mix(in oklab,var(--ac) 70%,#000),color-mix(in oklab,var(--ac) 60%,#fff));text-decoration-color:color-mix(in srgb,currentColor 35%,#0000);text-underline-offset:2px}:is(p,li,td,th,h1,h2,h3,blockquote,figcaption){unicode-bidi:plaintext}
/* headings of folders (h1), feeds (h2) and entries (h3), with a triangle for folding; [hidden] is what folded headings hold */
h1,h2,h3{border:0;cursor:pointer;font-family:system-ui,sans-serif}h1{font-size:1.5em;font-weight:650;margin:2.8em 0 .6em;padding:0 0 .3em;border-bottom:2px solid var(--ac)}h3 a{text-decoration:none}h3 a:hover{text-decoration:underline}h3 a:focus{outline:2px solid var(--ac);outline-offset:2px}
h2{font-size:1.25em;font-weight:600;margin:2em 0 .5em;padding:.25em .6em;border-left:3px solid var(--ac);border-radius:0 4px 4px 0;background:color-mix(in srgb,var(--ac) 7%,#0000)}h3{font-size:1.2em;font-weight:650;margin:.6em 0 .35em;padding:.15em 0 .15em .6em;border-left:3px solid color-mix(in srgb,var(--ac) 60%,#0000);line-height:1.35}
h2+hr,[hidden]{display:none!important}.one :is(h1,h2)::before,.folded::before{content:"\25BE ";font-size:.7em;opacity:.45}.folded::before{content:"\25B8 "}
article+article{border-top:1px solid var(--line);margin-top:2.2em}.one article:has(>h3.folded)>:not(h3){display:none}.one::after{content:"";display:block;height:70vh}/* so the last entries can reach the top */
/* the sidebar (#toc) and the list of entries (#list), with grips to resize them */#toc,#list,:not(li,blockquote,td,article)>p:first-of-type+ul{position:fixed;inset:0 auto 0 0;width:var(--w);overflow:auto;box-sizing:border-box;z-index:9;font:calc(12.5px * var(--z,1))/1.75 system-ui,sans-serif;background:var(--vscode-sideBar-background,var(--side,Canvas));border-right:1px solid var(--line)}#toc,:not(li,blockquote,td,article)>p:first-of-type+ul{padding:.6em .5em!important}
#toc summary{cursor:pointer;white-space:nowrap}#toc summary::marker{color:color-mix(in srgb,currentColor 40%,#0000)}#toc summary a{display:inline-block;width:calc(100% - 1.1em);box-sizing:border-box;vertical-align:top}#toc summary a,#all{font-weight:600}#toc a span{font-weight:400}#toc details details,#toc details>a{margin-left:.9em}
:not(li,blockquote,td,article)>p:first-of-type+ul,:not(li,blockquote,td,article)>p:first-of-type+ul ul{margin:0;padding:0 0 0 .9em;list-style:none}:not(li,blockquote,td,article)>p:first-of-type+ul li{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}:not(li,blockquote,td,article)>p:first-of-type+ul a{text-decoration:none;color:inherit}:not(li,blockquote,td,article)>p:first-of-type+ul>li>a,:not(li,blockquote,td,article)>p:first-of-type+ul>li>ul>li>a{font-weight:600}#toc a{display:block;padding:0 .4em;border-radius:4px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;text-align:left;text-decoration:none;color:inherit;cursor:pointer}#toc a:hover,.row:hover{background:color-mix(in srgb,var(--ac) 10%,#0000)}#all{display:block}
.cur{background:color-mix(in srgb,var(--ac) 17%,#0000)!important;color:color-mix(in oklab,var(--ac) 55%,CanvasText)!important}.grip{position:fixed;inset:0 auto 0 calc(var(--g) - 5px);width:10px;cursor:col-resize;z-index:10}.grip:is(:hover,:active){background:linear-gradient(90deg,#0000 4px,var(--ac) 4px 6px,#0000 6px)}
#list{left:var(--w);width:var(--lw);font:calc(13px * var(--z,1))/1.4 system-ui,sans-serif}#lh{position:sticky;top:0;padding:.7em .9em;font-weight:650;background:inherit;border-bottom:1px solid var(--line)}#grip{--g:var(--w)}#grip2{--g:calc(var(--w) + var(--lw))}
.row{display:block;padding:.55em .9em;border-bottom:1px solid var(--line);color:inherit;text-decoration:none;cursor:pointer}.row b{display:block;font-weight:600}.info{display:flex;gap:.8em;margin-top:.2em;opacity:.6;white-space:nowrap}.info span{min-width:0;overflow:hidden;text-overflow:ellipsis}.info span:nth-child(2){flex:1;text-align:center}.info span:last-child{flex:none}.row.read b{font-weight:400;opacity:.7}h3 .info{margin-top:.15em;font-size:.62em;font-weight:500;opacity:.55}
/* three panes show the sidebar's folders and feeds, the list, and the chosen entry; one column, the sidebar's entries too */#list,#grip2,.one #all,.three #toc details>a,.three :is(h1,h2,article:not(.sel)),.three>p{display:none}.three{--x:calc(var(--w) + var(--lw))}.three :is(#list,#grip2){display:block}.three article.sel{display:block!important;border:0;margin:0;padding-top:1.2em}
#menu{display:none;position:fixed;right:16px;bottom:16px;z-index:10;width:48px;height:48px;border:0;border-radius:50%;font-size:22px;color:#fff;background:var(--ac);box-shadow:0 2px 8px #0004;cursor:pointer}
#toast{position:fixed;left:50%;bottom:24px;transform:translateX(-50%);z-index:11;padding:.4em .9em;border-radius:6px;font:13px system-ui,sans-serif;color:#fff;background:var(--ac);opacity:0;transition:opacity .3s;pointer-events:none}#toast.on{opacity:1}
#bar{display:flex;flex-wrap:wrap;gap:3px;margin:0 0 .5em}#bar button{flex:1;min-width:28px;padding:2px 0;border:1px solid var(--line);border-radius:4px;background:none;color:inherit;font:13px system-ui,sans-serif;cursor:pointer}#bar button:hover{background:color-mix(in srgb,var(--ac) 12%,#0000)}#bar [title^=Accent]{color:var(--ac)}
/* phones: the sidebar slides over the page from the ☰ button; computers: it hides (and the button shows) while shut */@media(min-width:701px){body:has(#toc.shut){--w:0px}#toc.shut,#toc.shut~#grip{display:none}#toc.shut~#menu{display:block}}
@media(max-width:700px){:not(li,blockquote,td,article)>p:first-of-type+ul{display:none}body{--w:0px;--pad:12px;margin:0;overflow-wrap:break-word}#toc{width:min(300px,85vw);font-size:calc(15px * var(--z,1));line-height:2.4;transform:translateX(-100%);transition:transform .2s}#toc.open{transform:none;box-shadow:0 0 24px #0004}#grip{display:none}#menu{display:block}}</style>"""
JS = r"""<script>(() => {  /* the views and keys that rss2md.py's docstring describes */ const make = tag => document.createElement(tag), all = selector => [...document.querySelectorAll(selector)], body = document.body, root = document.documentElement.style, setting = name => getComputedStyle(body).getPropertyValue(name).trim();
const VIEW = setting("--view"), MODES = ["expanded", "fold_previous", "expand_current"], wide = matchMedia("(min-width:1100px)"), narrow = matchMedia("(max-width:700px)"), px = (x, low, high) => Math.min(Math.max(low, x), high) + "px";
let mode = setting("--fold-read"), three, forced, sel, scope, queued;  /* three: whether three panes show; forced: set by t; sel and scope: the entry and feed (null for all) they show */
document.querySelector(":not(li,blockquote,td,article)>p:first-of-type+ul")?.remove();  /* the list right after the title, wherever the viewer puts the page */ all("hr").forEach(hr => hr.nextElementSibling?.tagName == "H3" && hr.remove());  /* the .md's contents list goes (the sidebar replaces it), each entry becomes an article, and the lines between entries go */
/* sections: folders (level 1), feeds (2) and entries (3) in page order, with heading, element (an entry's article), sidebar link, entries, and the details holding them */
const sections = [], folders = [], feeds = [], entries = [], nav = make("nav"), list = make("div"), listTitle = make("div"), allLink = make("a"), menu = make("button"), toast = make("div"), bar = make("div");
for (const h of all("h1,h2,h3")) { const level = +h.tagName[1], s = {level, h, el: h, link: make("a"), entries: []}, folder = folders.at(-1), feed = feeds.at(-1); sections.push(s); s.link.textContent = h.textContent; s.link.dir = "auto";
  s.link.onclick = e => { e.preventDefault(); nav.classList.remove("open"); if (!three) goTo(s); else if (level < 3) show(s) }; h.onclick = e => e.target.closest("a") || (level == 3 ? s.read = s.folded = !s.folded : s.details.open = !s.details.open, update());
  if (level == 3) {  /* the entry's article holds everything up to the next heading; its row in the list shows its title, feed and time */ s.el = make("article"); h.before(s.el); for (let n = h; n && (n == h || !/^(H[123]|STYLE|SCRIPT)$/.test(n.nodeName));) { const next = n.nextSibling; s.el.append(n); n = next }
    const byline = s.el.querySelector("h3+p>em:only-child"), [first = "", ...rest] = byline?.textContent.split(" · ") || [], time = new Date(first), dated = !isNaN(time), authors = (dated ? rest : [first, ...rest]).join(" · ");  /* the byline: date, then authors */
    const info = () => { const line = make("small"); line.className = "info"; line.append(...[`${folder.link.textContent} › ${feed.link.textContent}`, authors, dated ? ago(time) : ""].map(text => Object.assign(make("span"), {textContent: text, dir: "auto"}))); if (dated) line.title = first; return line };  /* one line: folder › feed on the left, authors in the middle, how long ago on the right (the full date on hover) */
    if (byline) byline.parentElement.hidden = true;  /* the heading's line now says what the byline said */
    s.row = make("a"); s.row.className = "row"; s.row.onclick = () => { s.read = true; s.kept = false; pick(s) };  /* clicking a row marks its entry read */  s.row.innerHTML = "<b dir=auto></b>"; s.row.children[0].textContent = h.textContent; s.row.append(info());
    h.append(info()); const a = h.querySelector("a"); if (a) a.onclick = a.onauxclick = e => e.button < 2 && (s.read = true, s.kept = false, update());  /* the line shows under the title in every view, even when the entry is folded; opening the entry (left or middle click) marks it read */
    Object.assign(s, {feed, folder, holders: [feed.details, folder.details]}); feed.entries.push(s); folder.entries.push(s); feed.details.append(s.link); list.append(s.row); entries.push(s); continue }
  s.details = make("details"); s.details.open = true; s.details.ontoggle = () => update(); s.details.append(make("summary")); s.details.firstChild.append(s.link); if (level == 2) { Object.assign(s, {folder, holders: [s.details, folder.details]}); folder.details.append(s.details); feeds.push(s) } else { s.holders = [s.details]; nav.append(s.details); folders.push(s) } }
allLink.id = "all"; allLink.append("All", allLink.count = make("span")); allLink.onclick = e => { e.preventDefault(); show(null) }; nav.prepend(bar, allLink); bar.id = "bar"; nav.id = "toc"; list.id = "list"; listTitle.id = "lh"; list.prepend(listTitle); menu.id = "menu"; menu.textContent = "☰"; menu.onclick = () => side(); toast.id = "toast";
for (const s of [...folders, ...feeds]) s.link.append(s.count = make("span"));  /* how many entries are unread, which update keeps; inside the link, which spans the line, so all of it chooses */ body.prepend(nav, grip("grip", x => root.setProperty("--w", px(x, 120, innerWidth * .5))), list, grip("grip2", x => root.setProperty("--lw", px(x - nav.getBoundingClientRect().right, 160, innerWidth * .6))), menu, toast);
const shown = items => items.filter(s => s.el.offsetParent), topOf = s => s ? (s.el.offsetParent ? s.el.getBoundingClientRect().top : NaN) : Infinity, parent = (s, level) => level == 2 ? s.feed : s.folder, listed = e => !scope || e.feed == scope || e.folder == scope;
function grip(id, resize) { const g = make("div"); g.id = id; g.className = "grip"; g.onpointerdown = e => { e.preventDefault(); g.setPointerCapture(e.pointerId) }; g.onpointermove = e => g.hasPointerCapture(e.pointerId) && resize(e.clientX); return g }
/* the current entry, feed or folder: in three panes, the chosen entry's; in one column, the one at the window's top, where a heading's is the first entry shown under it */
function current(level) { if (three) return sel && (level == 3 ? sel : parent(sel, level)); const at = shown(sections).findLast(s => topOf(s) <= 10) || sections[0], entry = at.level == 3 ? at : at.entries.find(e => e.el.offsetParent);
  return level == 3 ? entry : entry ? parent(entry, level) : at.level == level ? at : at.level > level ? parent(at, level) : feeds.find(f => f.folder == at && f.el.offsetParent) }
/* one column: update hides what folded folders and feeds hold, and goTo goes to s, folding as fold_read says (fold_previous folds only going on by entry) */
function update() { for (const s of sections) { s.el.hidden = s.level > 1 && !(s.folder.details.open && (s.level == 2 || s.feed.details.open)); s.h.classList.toggle("folded", s.level == 3 ? !!s.folded : !s.details.open); s.row?.classList.toggle("read", !!s.read) }
  for (const s of [...folders, ...feeds, {count: allLink.count, entries}]) s.count.textContent = ` (${s.entries.filter(e => !e.read).length})`; highlight() }
function ago(time) { const seconds = (time - Date.now()) / 1000, [unit, size] = [["year", 31536e3], ["month", 2592e3], ["day", 86400], ["hour", 3600], ["minute", 60]].find(([, size]) => Math.abs(seconds) >= size) || ["minute", 60]; return new Intl.RelativeTimeFormat([], {style: "short"}).format(Math.round(seconds / size), unit) }
function say(text) { toast.textContent = text; toast.className = "on"; clearTimeout(say.timer); say.timer = setTimeout(() => toast.className = "", 1500) } function reveal(s) { s.folded = false; s.holders.forEach(d => d.open = true); update(); s.el.scrollIntoView() } function last(e) { if (!e || mode == "expanded") return; e.read = e.folded = true; e.kept = false; update(); say("Read") }  /* q or w with nowhere to go marks the entry read, as leaving it would */
function goTo(s, onward) { const left = current(3), next = s.level == 3 ? s : s.entries[0]; if (left && left != next && (mode == "expand_current" || onward && mode == "fold_previous")) {
  left.folded = left.read = true; if (mode == "fold_previous") left.holders.forEach(d => d.contains(s.link) || (d.open = false)) } if (mode == "expand_current") next.folded = false; reveal(s) }
/* three panes: pick shows an entry, and show lists a folder's or feed's entries (all for null) and picks entry, or else the chosen one if listed, or else the first */
function pick(entry) { if (!entry) return; if (sel && sel != entry && mode != "expanded" && !sel.kept) sel.folded = sel.read = true; sel = entry; entries.forEach(e => e.el.classList.toggle("sel", e == entry)); scrollTo(0, 0); update() }
function show(feed, entry) { scope = feed; listTitle.textContent = feed ? feed.h.textContent : "All"; entries.forEach(e => e.row.hidden = !listed(e)); pick(entry || (sel && listed(sel) ? sel : entries.find(listed))) }
/* goes by entry (level 3), feed (2) or folder (1), forward (d 1) or back (-1); in one column, forward skips what is folded, and back goes to the start of the current one, then opens the one before;
   in three panes, a/s go through all, the folders and the feeds, and entries run on into the next feed (or folder, when it lists one), or back into the previous one's last entry (from the first, to the first entry of all); other: that list, undefined past either end */
function go(level, d) { const items = [, folders, feeds, entries][level], lists = [null, ...(level == 2 ? sections.filter(s => s.level < 3) : scope?.level == 1 ? folders : feeds)], other = lists[lists.indexOf(scope) + d], inList = entries.filter(listed), next = inList[inList.indexOf(sel) + d];
  if (!three) { const candidates = d > 0 ? shown(items) : items, at = current(level), i = candidates.indexOf(at), to = d > 0 ? candidates[i + 1] : topOf(at) < -9 ? at : candidates[i - 1]; return to ? goTo(to, level == 3 && d > 0) : level == 3 && last(at) }
  if (level == 1) { const folder = folders[folders.indexOf(scope?.folder || scope) + d]; return folder && show(folder) } if (level == 2) return other !== undefined && show(other); if (next) pick(next); else if (other !== undefined) show(other, d > 0 ? other.entries[0] : other ? other.entries.at(-1) : entries[0]); else last(sel) }
function highlight() { all(".cur").forEach(x => x.classList.remove("cur")); if (three) { (scope?.link || allLink).classList.add("cur"); sel?.row.classList.add("cur"); return sel?.row.scrollIntoView({block: "nearest"}) }
  const entry = current(3); [...(entry ? [entry.folder, entry.feed] : [current(1), current(2)]), entry].forEach(s => s?.link.classList.add("cur")); entry?.link.scrollIntoView({block: "nearest"}) }
/* side shows or hides the sidebar (on phones, over the page), or flips it; view shows three panes or one column, as t or else the view setting says, each starting at the entry the other showed */
const sideShown = () => narrow.matches ? nav.classList.contains("open") : !nav.classList.contains("shut");  /* on phones the sidebar opens over the page, on computers it shuts */
function side(open) { open ??= !sideShown(); const phone = narrow.matches; nav.classList.toggle("open", phone && open); nav.classList.toggle("shut", !phone && !open); fit() }
function fit() { if (!nav.offsetWidth) return; bar.hidden = true; nav.style.width = "max-content"; const need = 2 * nav.offsetWidth - nav.clientWidth; nav.style.width = ""; bar.hidden = false; root.setProperty("--w", `min(${need}px, var(--wmax))`) }  /* the sidebar only as wide as its names (plus any scrollbar), up to sidebar_px; the toolbar wraps to fit */
/* the toolbar's buttons, for the open page only: text size, light or dark, accent colour, view (one column, with the sidebar, or three panes), and fold_read */ function button(label, title, act) { const b = make("button"); b.textContent = label; b.title = title; b.onclick = act; bar.append(b) }
function font(change) { const size = parseFloat(getComputedStyle(body).fontSize); font.start ??= size; body.style.fontSize = size + change + "px"; root.setProperty("--z", (size + change) / font.start); fit(); say(`Text ${body.style.fontSize}`) }  /* the panes' text scales with it (--z) */
function theme() { const now = getComputedStyle(document.documentElement).colorScheme, dark = now == "dark" || now != "light" && matchMedia("(prefers-color-scheme: dark)").matches; root.colorScheme = dark ? "light" : "dark"; say(dark ? "Light" : "Dark") }
function palette() { const colors = ["#1a9e8f", "#8a5cd8", "#d9822b", "#d14f6a", "#3a8d3f", "#5b6ee1"], next = colors[colors.indexOf(root.getPropertyValue("--ac")) + 1] || colors[0]; root.setProperty("--ac", next); say(`Accent ${next}`) }
function nextView() { if (three) { forced = false; view(); side(false) } else if (!sideShown()) side(true); else { forced = true; view() } say(three ? "Three panes" : sideShown() ? "One column and sidebar" : "One column") }
function view() { const want = forced ?? (VIEW == "3" || VIEW == "dynamic" && wide.matches), at = current(3), before = three; if (want === three) return; three = want; body.classList.toggle("three", three); body.classList.toggle("one", !three); fit();
  if (three) show(at && scope && !listed(at) ? at.feed : scope ?? null, at || entries[0]); else if (before && at) reveal(at) }  /* three panes list the entry's feed unless they listed it already */
const step = () => 4 * (parseFloat(getComputedStyle(body).lineHeight) || 24), keys = {"`": () => side(), Escape: () => side(false), q: () => go(3, -1), w: () => go(3, 1), a: () => go(2, -1), s: () => go(2, 1), 3: () => go(1, -1), 4: () => go(1, 1),
  1: () => scrollBy(0, three ? -step() : Math.min(0, Math.max(-step(), topOf(current(3))))), 2: () => { const s = shown(sections); scrollBy(0, three ? step() : Math.min(step(), topOf(s[s.indexOf(current(3)) + 1]))) },  /* in one column, not past the entry's start or end */
  e: () => { const folder = current(1); if (folder) folder.details.open = !folder.details.open }, r: () => { const e = current(3); if (!e) return; if (three) e.kept = !(e.read = !e.read); else e.read = e.folded = !e.folded; update(); three || topOf(e) < 0 && e.el.scrollIntoView(); say(e.read ? "Read" : "Unread") }, R: () => { const group = three ? scope : current(2), items = group ? group.entries : entries, unread = items.some(e => !e.read); items.forEach(e => { e.read = e.folded = unread; e.kept = false }); update(); three || topOf(group) < 0 && group.el.scrollIntoView(); say(`${unread ? "Read" : "Unread"}: ${group ? group.h.textContent : "All"}`) },  /* in three panes, an entry marked unread stays so when left; shift+r marks the whole list (one column: the current feed) read, or unread when it is all read, which leaving entries marks read again */
  t: () => { forced = !three; view(); say(three ? "Three panes" : "One column") }, d: () => { const e = current(3), a = e?.h.querySelector("a"); if (!a) return; e.read = true; e.kept = false; update(); body.classList.contains("vscode-body") ? a.focus() : a.click() },  /* d opens the entry and marks it read; VS Code opens only real clicks */
  y: () => { const e = current(3); mode = MODES[(MODES.indexOf(mode) + 1) % 3]; if (mode != "fold_previous") entries.forEach(x => x.folded = mode == "expand_current" && x != e); update(); if (e && !three) e.el.scrollIntoView(); say("fold_read: " + mode) }};
button("A−", "Smaller text", () => font(-1)); button("A+", "Larger text", () => font(1)); button("◐", "Light or dark", theme); button("●", "Accent colour", palette); button("▥", "View", nextView); button("▸", "fold_read", () => keys.y());
if (mode == "expand_current") entries.forEach((e, i) => e.folded = i > 0); if (VIEW == "1") side(false); else if (VIEW == "2" && narrow.matches) side(true); update(); view(); wide.onchange = () => { forced = undefined; view() };
addEventListener("keydown", e => e.ctrlKey || e.metaKey || e.altKey || keys[e.key]?.()); addEventListener("click", e => e.target.closest("#toc,#menu") || nav.classList.remove("open")); addEventListener("scroll", () => three || queued || (queued = requestAnimationFrame(() => { queued = 0; highlight() })));  /* at most once a frame */ })()</script>"""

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
        link, paragraph = lxml.html.Element('a', href=src), lxml.html.Element('p'); link.text, paragraph.tail = f'{media.tag}: {src}', media.tail; paragraph.append(link); media.getparent().replace(media, paragraph)
    paragraph_key = lambda text: re.sub(r'\W+', '', re.sub(r'\]\([^)]*\)', '', text)).lower()[:40]  # recognizable both in the page and in the Markdown
    pictures = [(p.get('src'), p.get('alt', ''), [paragraph_key(q.text_content()) for q in p.xpath('following::p[position()<4]')]) for p in root.iter('img') if p.get('src')]
    # a page without an article is only menus and footers, while an excerpt too short for trafilatura is kept as its text and pictures
    excerpt = '\n\n'.join([html.escape(root.text_content().strip(), False)] + [f'![{alt}]({src})' for src, alt, _ in pictures]).strip() if is_excerpt else ''
    article = trafilatura.extract(root, url=url, output_format='markdown', include_images=True, include_links=True, include_tables=True,  # (it escapes "<")
                                  include_formatting=True, favor_recall=True) or excerpt
    lines = re.sub(r'^#{1,6}(?:[ \t]+|[ \t]*\n)(\S.*)$|^(?![-*+>|] |\d+[.)] )(\S.*)\n {0,3}(?:=+|-+)[ \t]*$', lambda h: f'**{h[1] or h[2]}**', article, flags=re.M).split('\n')  # bold lines, so the only headings are ours (both "# title" and a line underlined with === or ---)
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
    opml_path = pathlib.Path(sys.argv[1]); seen_path = STATE_FOLDER / f'{opml_path.stem}.seen.json'; state = json.loads(seen_path.read_text('utf-8')) if seen_path.exists() else {}
    settings, saved = DEFAULT_SETTINGS | state.get('settings', {}), state.get('feeds', {})  # saved: folder, then feed, then entry ids, newest first
    settings_css = (f'<style>:root{{--wmax:min({settings["sidebar_px"]}px,22vw);--w:var(--wmax);--ch:{settings["chars_per_line"]}ch;--lw:min({settings["list_px"]}px,30vw);--fold-read:{settings["fold_read"]};--view:{settings["view"]}' + (f';color-scheme:{settings["theme"]}' if settings['theme'] in ('light', 'dark') else '')
                    + (f';--ac:{settings["accent"]}' if settings['accent'] != 'system' else '') + '}' + (f'body{{font-size:{settings["text_px"]}px}}' if settings['text_px'] else '') + '</style>')
    seen = {entry_id for folder in saved.values() for ids in folder.values() for entry_id in ids}; session = requests.Session(); session.headers['User-Agent'] = USER_AGENT
    for scheme in ('http://', 'https://'): session.mount(scheme, requests.adapters.HTTPAdapter(pool_maxsize=DOWNLOAD_NUM))
    download = lambda url: (response := session.get(url, timeout=15)).raise_for_status() or response; entry_id = lambda entry: entry.get('id') or entry.get('link')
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
    with concurrent.futures.ProcessPoolExecutor() as pool: articles = list(tqdm.tqdm(pool.map(fullest_article, links, pages, feed_htmls, chunksize=4), total=len(new), desc='Articles'))  # extraction is the slow part, so it runs on every CPU core
    slugs, anchors, toc, markdown = {}, [], [], []  # anchors: the headings', in order; toc: the contents, a Markdown list that viewers applying the CSS show as the sidebar
    def add_heading(level: int, title: str, link: str = '', count: str = ''):
        """Adds a heading and its line in the contents, which links to the anchor GitHub and VS Code give the heading."""
        slug = re.sub(r'[^\w\- ]', '', title.lower()).replace(' ', '-'); repeat = slugs[slug] = slugs.get(slug, -1) + 1; slug += f'-{repeat}' * bool(repeat); anchors.append(slug)
        escaped = re.sub(r'([\\`*_\[\]#])', r'\\\1', html.escape(title, quote=False))
        markdown.append(f'\n{"#" * level} ' + (f'[{escaped}](<{link}>)' if link else escaped) + '\n'); toc.append(f'{"  " * (level - 1)}- [{escaped}](#{slug}){count}')
    for folder, folder_items in itertools.groupby(zip(new, articles), lambda item: item[0][0]):
        add_heading(1, folder)
        for feed, feed_items in itertools.groupby(folder_items, lambda item: item[0][1]):
            feed_items = list(feed_items); add_heading(2, feed, count=f' ({len(feed_items)})')
            for (*_, entry), article in feed_items:
                markdown.append('\n---\n'); add_heading(3, ' '.join((entry.get('title') or '(untitled)').split()), entry.get('link', '')); byline = re.sub(r'([\\`*_[\]<])', r'\\\1', ' · '.join(filter(None, [entry.get('published'), ', '.join(a['name'] for a in entry.get('authors', []) if a.get('name'))])))  # date and authors, escaped
                markdown.append(f'\n{f"*{byline}*" if byline else ""}\n\n{article}\n')
    output_name, title = opml_path.stem, f'{opml_path.stem}_{time.strftime("%Y%m%d%H%M")}'  # named after the OPML file
    (output_folder := pathlib.Path(settings['output_folder']).expanduser()).mkdir(parents=True, exist_ok=True); outputs = [output_folder / (output_name + suffix) for suffix in ('.md', '.html')]
    parts = [f'**{title}**\n\n' + '\n'.join(toc) + '\n', *markdown,  # plain Markdown, which the CSS and the script dress up where viewers apply them
             f'\n<!-- layout and keys, for viewers that apply CSS and run scripts -->\n{CSS}{settings_css}\n{JS}\n'] if new else [f'**{title}**\n\nNo new items.\n']
    outputs[0].write_text(''.join(parts), 'utf-8'); renderer = markdown_it.MarkdownIt('commonmark', {'html': True}).enable('table')  # the parts end in blank lines, so they render apart, which shows progress
    ids = iter(anchors); body = re.sub(r'<h([123])>', lambda h: f'<h{h[1]} id="{slug}">' if (slug := next(ids, None)) else h[0], ''.join(map(renderer.render, tqdm.tqdm(parts, desc='Page')))).replace('<img ', '<img loading="lazy" ').replace('<a href="#', '<a target=_self href="#')  # the contents' anchors, as GitHub and VS Code make them, which open in place
    outputs[1].write_text(f"<!doctype html><meta charset=utf-8><meta name=viewport content=\"width=device-width,initial-scale=1\">{'<base target=_blank>' * bool(settings['new_tab'])}<title>{title}</title><style>:root{{--side:light-dark(#f4f4f2,#1c1d21)}}"
                          "body{font:17px/1.65 system-ui,'Segoe UI',sans-serif;background:light-dark(#fcfcfb,#16171a);color:light-dark(#26282d,#d8d9dd)}"
                          f'pre{{overflow:auto;padding:.8em;border-radius:6px;background:var(--line)}}{"" if new else "body{display:grid;place-content:center;min-height:100vh;margin:0;text-align:center}"}</style>{body}', 'utf-8')
    for folder, feed, entry in reversed(new):  # newest first
        if entry_id(entry): saved.setdefault(folder, {}).setdefault(feed, []).insert(0, entry_id(entry))
    STATE_FOLDER.mkdir(parents=True, exist_ok=True); seen_path.write_text(json.dumps({'settings': settings, 'feeds': saved}, indent=1, ensure_ascii=False), 'utf-8')
    print(f'{len(new)} new items', *(path.resolve().as_uri() for path in outputs), sep='\n')  # terminals make file:// addresses clickable

if __name__ == '__main__': main()  # worker processes import this file, so main must not run then
