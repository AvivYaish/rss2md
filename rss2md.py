#!/usr/bin/env python3
"""
A very simple RSS "reader" which saves new articles (including their full contents) in fancy .md and .html files, both supporting light/dark modes, collapsible folders/feeds/items, resizable sidebar TOC, and keyboard shortcuts (r to mark as read, shift+r to mark a feed/folder as read, d to open an article and mark as read, e to collapse sections, t to switch between 1 and 3 pane views, y to change the auto-collapse/mark-as-read modes, ` to open the sidebar, 1/2 to scroll within an article, q/w move between articles, a/s between feeds, and 3/4 between folders). The sidebar's buttons do what the keys do.
Install: `pip install feedparser requests trafilatura markdown-it-py tqdm`
Run: `python rss2md.py feeds.opml`
Outputs can be found in: ~/.local/state/rss2md
The per-opml .json configuration file is also saved there, and it controls the following (where null is the default):
text_px, chars_per_line, sidebar_px (the sidebar's widest), list_px (the entry list), theme ("light", "dark" or "system"), accent (e.g., "#c05050", or "system"), output_folder (e.g., "~/Documents/rss"), archive_mb (pages with new items are also copied, with the time in their names, to the output folder's archive folder, whose oldest go once it passes this size; 0 for none), new_tab (whether the .html opens links in new tabs), view (1 for one column, 2 for it and a sidebar of folders, feeds and entries, 3 for a sidebar of folders and feeds, a list of the chosen folder's or feed's entries (or all), and the chosen entry, or "dynamic" for 3, 2 or 1 by the window's width), and fold_read ("fold_previous": moving on by entry folds the entry left, and its feed and folder once left, "expand_current": only the current entry is unfolded, or "expanded", entries left or folded by hand count as read).
To open links in the background in Firefox, go to about:config and turn on browser.tabs.loadDivertedInBackground.
"""
try: import msvcrt; lock = lambda file: msvcrt.locking(file.fileno(), msvcrt.LK_NBLCK, 1)  # Windows; either lock raises if another run holds it, and goes when its run ends, however it ends
except ImportError: import fcntl; lock = lambda file: fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
import base64, concurrent.futures, contextlib, hashlib, html, itertools, json, logging, os, pathlib, re, shutil, sqlite3, sys, tempfile, time, urllib.parse, xml.etree.ElementTree, feedparser, lxml.html, markdown_it, requests, tqdm, tqdm.contrib.concurrent, trafilatura

USER_AGENT = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:146.0) Gecko/20100101 Firefox/146.0'  # sites refuse the bare "Mozilla/5.0"
FIREFOX_FOLDERS = (os.path.expandvars(r'%APPDATA%\Mozilla\Firefox\Profiles'), '~/Library/Application Support/Firefox/Profiles', '~/.mozilla/firefox', '~/.config/mozilla/firefox', '~/snap/firefox/common/.mozilla/firefox')  # Windows, macOS, Linux
STATE_FOLDER = pathlib.Path('~/.local/state/rss2md').expanduser()  # where the .seen.json files go
DEFAULT_SETTINGS = {'text_px': None, 'chars_per_line': 100, 'sidebar_px': 220, 'list_px': 340, 'theme': 'system', 'accent': 'system', 'output_folder': '~/.local/state/rss2md', 'archive_mb': 100, 'fold_read': 'fold_previous', 'view': 'dynamic', 'new_tab': True}  # the settings a new .seen.json file starts with
SETTING_CSS = {'text_px': 'body{{font-size:{}px}}', 'chars_per_line': ':root{{--ch:{}ch}}', 'sidebar_px': ':root{{--wmax:min({}px,22vw)}}', 'list_px': ':root{{--lw:min({}px,30vw)}}', 'theme': ':root{{color-scheme:{}}}', 'accent': ':root{{--ac:{}}}', 'fold_read': ':root{{--fold-read:{}}}', 'view': ':root{{--view:{}}}'}  # how the settings reach the page (None and "system" leave the page's own)
DOWNLOAD_NUM = 16  # number of feeds and pages downloaded at once
DOWNLOAD_BYTES, DOWNLOAD_SECONDS = 20 * 2**20, 60  # the most a feed or page may hold and take
FULL_TEXT_LENGTH = 1500  # text length from which a feed's own article counts as full, so its page is not downloaded
LAZY_PICTURE = re.compile(r'^data:|blank|spacer|placeholder|lazy|1x1|pixel\.', re.I)  # addresses of the stand-in pictures that lazily loaded pages show first
DECORATION = re.compile(r'\b(icons?|logos?|avatars?|emojis?|badges?|sprites?|spacer)\b|\.svg\b|(?<![\d.])1?\d\d(x|%2C)1?\d\d(?!\d)', re.I)  # decorative or tiny pictures, which get dropped
CODE = re.compile(r'(^ {0,3}```.*?^ {0,3}```[ \t]*$)', re.M | re.S)  # fenced code, which is kept as it is
HEADING = re.compile(r'^((?:>|[-*+] |\d+[.)] | )*)#{1,6}(?:[ \t]+|[ \t]*\n)(\S.*)$|^(?![-*+>|] |\d+[.)] )(\S.*)\n {0,3}(?:=+|-+)[ \t]*$', re.M)  # both "# title" (also in quotes and lists) and a line underlined with === or ---
CSS = r"""/* layout: --w and --lw are the sidebar's and the list's widths, --x where the text starts, and the text is centered in the rest, at most --ch wide; --ui is the panes' font, which the text size buttons scale (--z), and --tint what marks a heading or what the mouse is over */
:root{--w:var(--wmax);--ac:var(--vscode-focusBorder,#5b6ee1);--line:color-mix(in srgb,currentColor 13%,#0000);--tint:color-mix(in srgb,var(--ac) 10%,#0000);--ui:calc(13px * var(--z,1))/1.4 system-ui,sans-serif;color-scheme:light dark;overflow-anchor:none}@supports(color:AccentColor){:root{--ac:var(--vscode-focusBorder,AccentColor)}}
body{--pad0:max(clamp(24px,3vw,56px),(100vw - var(--x,var(--w)) - var(--ch))/2);padding:0 var(--pad,var(--pad0)) 0 calc(var(--x,var(--w)) + var(--pad,var(--pad0)))!important;max-width:none!important}
img{max-width:100%;max-height:80vh;width:auto;height:auto;border-radius:4px}table{display:block;overflow-x:auto}blockquote{margin-left:0;padding-left:1em;border-left:3px solid var(--line)}hr{border:0;border-top:1px solid var(--line);margin:2.2em 0 0}
a{color:light-dark(color-mix(in oklab,var(--ac) 70%,#000),color-mix(in oklab,var(--ac) 60%,#fff));text-decoration-color:color-mix(in srgb,currentColor 35%,#0000);text-underline-offset:2px}:is(p,li,td,th,h1,h2,h3,blockquote,figcaption){unicode-bidi:plaintext}
/* headings of folders (h1), feeds (h2) and entries (h3); [hidden] is what folded headings hold */
h1,h2,h3{border:0;cursor:pointer;font-family:system-ui,sans-serif;font-weight:650}h1{font-size:1.5em;margin:2.8em 0 .6em;padding:0 0 .3em;border-bottom:2px solid var(--ac)}h3 a{text-decoration:none}h3 a:hover{text-decoration:underline}h3 a:focus{outline:2px solid var(--ac);outline-offset:2px}
h2{font-size:1.25em;margin:2em 0 .5em;padding:.25em .6em;border-left:3px solid var(--ac);border-radius:0 4px 4px 0;background:var(--tint)}h3{font-size:1.2em;margin:.6em 0 .35em;padding:.15em 0 .15em .6em;border-left:3px solid color-mix(in srgb,var(--ac) 60%,#0000);line-height:1.35}
h2+hr,[hidden]{display:none!important}article+article{border-top:1px solid var(--line);margin-top:2.2em}
/* one column: a triangle for folding, folded entries show only their headings, and space below so the last entries can reach the top */
.one{:is(h1,h2,.folded)::before{content:"\25BE ";font-size:.7em;opacity:.45}.folded::before{content:"\25B8 "}article:has(>h3.folded)>:not(h3){display:none}&::after{content:"";display:block;height:70vh}}
/* the sidebar (#toc, or without scripts the contents list after the title) and the list of entries (#list), with grips to resize them */
#toc,#list,:not(li,blockquote,td,article)>p:first-of-type+ul{position:fixed;inset:0 auto 0 0;width:var(--w);overflow:auto;box-sizing:border-box;z-index:9;padding:.6em .5em!important;font:var(--ui);line-height:1.75;background:var(--vscode-sideBar-background,var(--side,Canvas));border-right:1px solid var(--line)}
:not(li,blockquote,td,article)>p:first-of-type+ul{&,ul{margin:0;padding:0 0 0 .9em;list-style:none}li{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}a{text-decoration:none;color:inherit}&>li>a,&>li>ul>li>a{font-weight:600}@media(max-width:700px){display:none}}
#toc{a{display:block;padding:0 .4em;border-radius:4px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;text-align:left;text-decoration:none;color:inherit;cursor:pointer}summary{cursor:pointer;white-space:nowrap}summary::marker{color:color-mix(in srgb,currentColor 40%,#0000)}
  summary a{display:inline-block;width:calc(100% - 1.1em);box-sizing:border-box;vertical-align:top}summary a,#all{font-weight:600}a span{font-weight:400}details details,details>a{margin-left:.9em}}
#toc a:hover,.row:hover,#bar button:hover{background:var(--tint)}.cur{background:color-mix(in srgb,var(--ac) 17%,#0000)!important;color:color-mix(in oklab,var(--ac) 55%,CanvasText)!important}
.grip{position:fixed;inset:0 auto 0 calc(var(--g) - 5px);width:10px;cursor:col-resize;z-index:10}.grip:is(:hover,:active){background:linear-gradient(90deg,#0000 4px,var(--ac) 4px 6px,#0000 6px)}#grip{--g:var(--w)}#grip2{--g:calc(var(--w) + var(--lw))}
#list{left:var(--w);width:var(--lw);padding:0!important;line-height:1.4}#lh{position:sticky;top:0;padding:.7em .9em;font-weight:650;background:inherit;border-bottom:1px solid var(--line)}
.row{display:block;padding:.55em .9em;border-bottom:1px solid var(--line);color:inherit;text-decoration:none;cursor:pointer}.row b{display:block;font-weight:600}.info{display:flex;gap:.8em;margin-top:.2em;opacity:.6;white-space:nowrap}.info span{min-width:0;overflow:hidden;text-overflow:ellipsis}.info span:nth-child(2){flex:1;text-align:center}.info span:last-child{flex:none}.row.read b{font-weight:400;opacity:.7}h3 .info{margin-top:.15em;font-size:.62em;font-weight:500;opacity:.55}
/* three panes show the sidebar's folders and feeds, the list, and the chosen entry; one column, the sidebar's entries too */#list,#grip2,.one #all,.three #toc details>a,.three :is(h1,h2,article:not(.sel)),.three>p{display:none}.three{--x:calc(var(--w) + var(--lw))}.three :is(#list,#grip2){display:block}.three article.sel{display:block!important;border:0;margin:0;padding-top:1.2em}
#menu{display:none;position:fixed;right:16px;bottom:16px;z-index:10;width:48px;height:48px;border:0;border-radius:50%;font-size:22px;color:#fff;background:var(--ac);box-shadow:0 2px 8px #0004;cursor:pointer}
#toast{position:fixed;left:50%;bottom:24px;transform:translateX(-50%);z-index:11;padding:.4em .9em;border-radius:4px;font:var(--ui);color:#fff;background:var(--ac);opacity:0;transition:opacity .3s;pointer-events:none}#toast.on{opacity:1}
#bar{display:grid;grid-template-columns:repeat(auto-fill,minmax(28px,1fr));gap:3px;margin:0 0 .5em}#bar button{padding:2px 0;border:1px solid var(--line);border-radius:4px;background:none;color:inherit;font:var(--ui);cursor:pointer}#bar [title^=Accent]{color:var(--ac)}
/* phones: the sidebar slides over the page from the ☰ button; computers: it hides (and the button shows) while shut */@media(min-width:701px){body:has(#toc.shut){--w:0px}#toc.shut,#toc.shut~#grip{display:none}#toc.shut~#menu{display:block}}
@media(max-width:700px){body{--w:0px;--pad:12px;margin:0;overflow-wrap:break-word}#toc{width:min(300px,85vw);font-size:calc(15px * var(--z,1));line-height:2.4;transform:translateX(-100%);transition:transform .2s}#toc.open{transform:none;box-shadow:0 0 24px #0004}#grip{display:none}#menu{display:block}}"""
JS = r"""(() => {  /* the views and keys that rss2md.py's docstring describes */ const make = (tag, properties) => Object.assign(document.createElement(tag), properties), body = document.body, root = document.documentElement.style, setting = name => getComputedStyle(body).getPropertyValue(name).trim();
const VIEW = setting("--view"), MODES = ["expanded", "fold_previous", "expand_current"], wide = matchMedia("(min-width:1100px)"), narrow = matchMedia("(max-width:700px)"), px = (x, low, high) => Math.min(Math.max(low, x), high) + "px";
document.querySelector(":not(li,blockquote,td,article)>p:first-of-type+ul")?.remove();  /* the .md's contents list goes (the sidebar replaces it), as do the lines between entries (each entry becomes an article) */ document.querySelectorAll("hr").forEach(hr => hr.nextElementSibling?.tagName == "H3" && hr.remove());
/* sections: folders (level 1), feeds (2) and entries (3) in page order, each with name, heading, element (an entry's article), sidebar link, entries, and the details holding them; top (level 0) is all of them */
const sections = [], folders = [], feeds = [], nav = make("nav", {id: "toc"}), list = make("div", {id: "list"}), listTitle = make("div", {id: "lh"}), bar = make("div", {id: "bar"}), menu = make("button", {id: "menu", textContent: "☰", onclick: () => side()}), toast = make("div", {id: "toast"});
function section(level, name, h) { const s = {level, name, h, el: h, entries: [], link: make("a", {textContent: name, dir: "auto"})}; s.link.onclick = e => { e.preventDefault(); nav.classList.remove("open"); three ? level < 3 && show(s) : goTo(s) }; if (level < 3) s.link.append(s.count = make("span"));  /* how many entries are unread, which update keeps; inside the link, which spans the line, so all of it chooses */ return s }
const top = section(0, "All"), entries = top.entries; let mode = setting("--fold-read"), scope = top, lit = [], three, forced, sel, queued;  /* three: whether three panes show; forced: set by t; sel and scope: the entry and section they show; lit: what highlight marked */
top.link.id = "all"; nav.append(bar, top.link); list.append(listTitle);
for (const h of document.querySelectorAll("h1,h2,h3")) { const level = +h.tagName[1], s = section(level, h.textContent, h), folder = folders.at(-1), feed = feeds.at(-1); sections.push(s); h.onclick = e => e.target.closest("a") || (level == 3 ? toggle(s) : fold(s));
  if (level < 3) { s.details = make("details", {open: true, ontoggle: () => h.classList.contains("folded") == s.details.open && update()});  /* (only when the sidebar's triangle folded it, as fold updates by itself) */ s.details.append(make("summary")); s.details.firstChild.append(s.link);
    s.holders = level == 2 ? [s.details, (s.folder = folder).details] : [s.details]; (level == 2 ? folder.details : nav).append(s.details); (level == 2 ? feeds : folders).push(s); continue }
  s.el = make("article"); h.before(s.el); for (let n = h, next; n && (n == h || !/^(H[123]|STYLE|SCRIPT)$/.test(n.nodeName)); n = next) { next = n.nextSibling; s.el.append(n) }  /* the entry's article holds everything up to the next heading */
  const byline = h.nextElementSibling, [date, ...authors] = byline.textContent.split(" · "), time = new Date(date), a = h.querySelector("a");  /* the byline: date (or "undated"), then authors */
  const info = make("small", {className: "info", title: isNaN(time) ? "" : time.toLocaleString()}); info.append(...[`${folder.name} › ${feed.name}`, authors.join(" · "), isNaN(time) ? "" : ago(time)].map(textContent => make("span", {textContent, dir: "auto"})));  /* one line: folder › feed on the left, authors in the middle, how long ago on the right (the full date on hover) */
  byline.hidden = true; s.row = make("a", {className: "row", onclick: () => { mark(s, true); pick(s) }}); s.row.append(make("b", {textContent: s.name, dir: "auto"}), info.cloneNode(true)); h.append(info);  /* the line shows in the entry's row in the list and under its title in every view, even when the entry is folded, so the byline goes */
  if (a) a.onclick = a.onauxclick = e => e.button < 2 && (mark(s, true), update());  /* opening the entry (left or middle click, or d) marks it read, as clicking its row does */
  Object.assign(s, {feed, folder, holders: [feed.details, folder.details]}); [top, folder, feed].forEach(group => group.entries.push(s)); feed.details.append(s.link); list.append(s.row) }
body.prepend(nav, grip("grip", x => root.setProperty("--w", px(x, 120, innerWidth * .5))), list, grip("grip2", x => root.setProperty("--lw", px(x - nav.getBoundingClientRect().right, 160, innerWidth * .6))), menu, toast);
const shown = items => items.filter(s => s.el.offsetParent), topOf = s => s ? (s.el.offsetParent ? s.el.getBoundingClientRect().top : NaN) : Infinity, parent = (s, level) => level == 2 ? s.feed : s.folder, listed = e => [top, e.folder, e.feed].includes(scope);
function grip(id, resize) { const g = make("div", {id, className: "grip"}); g.onpointerdown = e => { e.preventDefault(); g.setPointerCapture(e.pointerId) }; g.onpointermove = e => g.hasPointerCapture(e.pointerId) && resize(e.clientX); return g }
/* the current entry, feed or folder: in three panes, the chosen entry's; in one column, the one at the window's top, where a heading's is the first entry shown under it */
function current(level) { if (three) return sel && (level == 3 ? sel : parent(sel, level)); const at = sections.findLast(s => topOf(s) <= 10) || sections[0], entry = at.level == 3 ? at : at.entries.find(e => e.el.offsetParent);
  return level == 3 ? entry : entry ? parent(entry, level) : at.level == level ? at : at.level > level ? parent(at, level) : feeds.find(f => f.folder == at && f.el.offsetParent) }
/* every change of an entry goes through mark (read, folded, and kept: marked unread by hand in three panes, so it stays unread when left); toggle is r or a click on an entry's heading, and fold e or a click on a folder's or feed's */
const mark = (e, read, folded = e.folded, kept = false) => Object.assign(e, {read, folded, kept});
function toggle(e) { const read = three ? !e.read : !e.folded; mark(e, read, read, three && !read); update(); three || topOf(e) < 0 && e.el.scrollIntoView(); say(read ? "Read" : "Unread") }
function fold(s) { s.details.open = !s.details.open; update() }
/* update shows the sections' state: in one column it hides what folded folders and feeds hold; highlight marks the current ones in the sidebar and the list */
function update() { for (const s of sections) { s.el.hidden = s.level > 1 && !(s.folder.details.open && (s.level == 2 || s.feed.details.open)); s.h.classList.toggle("folded", s.level == 3 ? !!s.folded : !s.details.open); s.row?.classList.toggle("read", !!s.read) }
  for (const s of [top, ...folders, ...feeds]) s.count.textContent = ` (${s.entries.filter(e => !e.read).length})`; highlight() }
function highlight() { const entry = current(3), now = three ? [scope.link, sel?.row] : (entry ? [entry.folder, entry.feed, entry] : [current(1), current(2)]).map(s => s?.link); if (now.length == lit.length && now.every((x, i) => x == lit[i])) return;
  lit.forEach(x => x?.classList.remove("cur")); (lit = now).forEach(x => x?.classList.add("cur")); now.at(-1)?.scrollIntoView({block: "nearest"}) }
function ago(time) { const seconds = (time - Date.now()) / 1000, [unit, size] = [["year", 31536e3], ["month", 2592e3], ["day", 86400], ["hour", 3600], ["minute", 60]].find(([, size]) => Math.abs(seconds) >= size) || ["minute", 60]; return new Intl.RelativeTimeFormat([], {style: "short"}).format(Math.round(seconds / size), unit) }
function say(text) { toast.textContent = text; toast.className = "on"; clearTimeout(say.timer); say.timer = setTimeout(() => toast.className = "", 1500) } function reveal(s) { s.folded = false; s.holders.forEach(d => d.open = true); update(); s.el.scrollIntoView() } function last(e) { if (!e || mode == "expanded") return; mark(e, true, true); update(); say("Read") }  /* q or w with nowhere to go marks the entry read, as leaving it would */
/* one column: goTo goes to s, folding as fold_read says (fold_previous folds only going on by entry) */
function goTo(s, onward) { const left = current(3), next = s.level == 3 ? s : s.entries[0]; if (left && left != next && (mode == "expand_current" || onward && mode == "fold_previous")) {
  mark(left, true, true); if (mode == "fold_previous") left.holders.forEach(d => d.contains(s.link) || (d.open = false)) } if (mode == "expand_current") next.folded = false; reveal(s) }
/* three panes: pick shows an entry, and show lists a section's entries and picks entry, or else the chosen one if listed, or else the first */
function pick(entry) { if (!entry) return; if (sel && sel != entry && mode != "expanded" && !sel.kept) mark(sel, true, true); sel?.el.classList.remove("sel"); (sel = entry).el.classList.add("sel"); scrollTo(0, 0); update() }
function show(group, entry) { scope = group; listTitle.textContent = group.name; entries.forEach(e => e.row.hidden = !listed(e)); pick(entry || (sel && listed(sel) ? sel : group.entries[0])) }
/* goes by entry (level 3), feed (2) or folder (1), forward (d 1) or back (-1); in one column, forward skips what is folded, and back goes to the start of the current one, then opens the one before;
   in three panes, a/s go through all, the folders and the feeds, and entries run on into the next feed (or folder, when it lists one), or back into the previous one's last entry (from the first, to the first entry of all); other: that list, undefined past either end */
function go(level, d) { if (!three) { const items = [, folders, feeds, entries][level], candidates = d > 0 ? shown(items) : items, at = current(level), i = candidates.indexOf(at), to = d > 0 ? candidates[i + 1] : topOf(at) < -9 ? at : candidates[i - 1]; return to ? goTo(to, level == 3 && d > 0) : level == 3 && last(at) }
  const lists = [top, ...(level == 2 ? sections.filter(s => s.level < 3) : scope.level == 1 ? folders : feeds)], other = level == 1 ? folders[folders.indexOf(scope.folder || scope) + d] : lists[lists.indexOf(scope) + d], next = scope.entries[scope.entries.indexOf(sel) + d];
  if (level < 3) other && show(other); else if (next) pick(next); else if (other) show(other, d > 0 || other == top ? other.entries[0] : other.entries.at(-1)); else last(sel) }
/* side shows or hides the sidebar (on phones, over the page), or flips it; view shows three panes or one column, as t or else the view setting says, each starting at the entry the other showed */
const sideShown = () => narrow.matches ? nav.classList.contains("open") : !nav.classList.contains("shut");  /* on phones the sidebar opens over the page, on computers it shuts */
function side(open = !sideShown()) { const phone = narrow.matches; nav.classList.toggle("open", phone && open); nav.classList.toggle("shut", !phone && !open); fit() }
function fit() { if (!nav.offsetWidth) return; bar.hidden = true; nav.style.width = "max-content"; const need = 2 * nav.offsetWidth - nav.clientWidth; nav.style.width = ""; bar.hidden = false; root.setProperty("--w", `min(${need}px, var(--wmax))`) }  /* the sidebar only as wide as its names (plus any scrollbar), up to sidebar_px; the toolbar wraps to fit */
function font(change) { const size = parseFloat(getComputedStyle(body).fontSize); font.start ??= size; body.style.fontSize = size + change + "px"; root.setProperty("--z", (size + change) / font.start); fit(); say(`Text ${body.style.fontSize}`) }  /* the panes' text scales with it (--z) */
function theme() { const now = getComputedStyle(document.documentElement).colorScheme, dark = now == "dark" || now != "light" && matchMedia("(prefers-color-scheme: dark)").matches; root.colorScheme = dark ? "light" : "dark"; say(dark ? "Light" : "Dark") }
function palette() { const colors = ["#1a9e8f", "#8a5cd8", "#d9822b", "#d14f6a", "#3a8d3f", "#5b6ee1"], next = colors[colors.indexOf(root.getPropertyValue("--ac")) + 1] || colors[0]; root.setProperty("--ac", next); say(`Accent ${next}`) }
function view() { const want = forced ?? (VIEW == "3" || VIEW == "dynamic" && wide.matches), at = current(3), before = three; if (want === three) return; three = want; body.classList.toggle("three", three); body.classList.toggle("one", !three); fit();
  if (three) show(at && !listed(at) ? at.feed : scope, at || entries[0]); else if (before && at) reveal(at) }  /* three panes list the entry's feed unless they listed it already */
const step = () => 4 * (parseFloat(getComputedStyle(body).lineHeight) || 24), keys = {"`": () => side(), Escape: () => side(false), q: () => go(3, -1), w: () => go(3, 1), a: () => go(2, -1), s: () => go(2, 1), 3: () => go(1, -1), 4: () => go(1, 1),
  1: () => scrollBy(0, three ? -step() : Math.min(0, Math.max(-step(), topOf(current(3))))), 2: () => { const s = shown(sections); scrollBy(0, three ? step() : Math.min(step(), topOf(s[s.indexOf(current(3)) + 1]))) },  /* in one column, not past the entry's start or end */
  e: () => { const folder = current(1); folder && fold(folder) }, r: () => { const e = current(3); e && toggle(e) }, t: () => { forced = !three; view(); say(three ? "Three panes" : "One column") },
  R: () => { const group = three ? scope : current(2) || current(1), read = group.entries.some(e => !e.read); group.entries.forEach(e => mark(e, read, read)); update(); three || topOf(group) < 0 && group.el.scrollIntoView(); say(`${read ? "Read" : "Unread"}: ${group.name}`) },  /* shift+r marks the whole list (one column: the current feed, or folder when it is folded) read, or unread when it is all read, which leaving entries marks read again */
  d: () => { const a = current(3)?.h.querySelector("a"); a && (body.classList.contains("vscode-body") ? (a.focus(), a.onclick({button: 0})) : a.click()) },  /* VS Code opens only real clicks, so there d goes to the link, for Enter to open */
  y: () => { const e = current(3); mode = MODES[(MODES.indexOf(mode) + 1) % 3]; if (mode != "fold_previous") entries.forEach(x => x.folded = mode == "expand_current" && x != e); update(); if (e && !three) e.el.scrollIntoView(); say("fold_read: " + mode) }};
/* the toolbar's buttons, for the open page only: text size, light or dark, accent colour, and what the keys `, t and y do (sidebar, view and fold_read) */
for (const [textContent, title, act] of [["A−", "Smaller text", () => font(-1)], ["A+", "Larger text", () => font(1)], ["◐", "Light or dark", theme], ["●", "Accent colour", palette], ["☰", "Sidebar", keys["`"]], ["▥", "View", keys.t], ["▸", "fold_read", keys.y]]) bar.append(make("button", {textContent, title, onclick: () => act()}));
if (mode == "expand_current") entries.forEach((e, i) => e.folded = i > 0); if (VIEW == "1") side(false); else if (VIEW == "2" && narrow.matches) side(true); update(); view(); wide.onchange = () => { forced = undefined; view() };
addEventListener("keydown", e => e.ctrlKey || e.metaKey || e.altKey || keys[e.key]?.()); addEventListener("click", e => e.target.closest("#toc,#menu") || nav.classList.remove("open")); addEventListener("scroll", () => three || queued || (queued = requestAnimationFrame(() => { queued = 0; highlight() })), {passive: true});  /* at most once a frame */ })()"""
PAGE = ('<!doctype html><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1">'  # the .html: whatever a feed holds, it runs only our script and loads only pictures
        f'''<meta http-equiv=Content-Security-Policy content="default-src 'none';img-src http: https: data:;style-src 'unsafe-inline';form-action 'none';script-src 'sha256-{base64.b64encode(hashlib.sha256(JS.encode()).digest()).decode()}'">'''
        '{}<title>{}</title><style>:root{{--side:light-dark(#f4f4f2,#1c1d21)}}body{{font:17px/1.65 system-ui,sans-serif;background:light-dark(#fcfcfb,#16171a);color:light-dark(#26282d,#d8d9dd)}}pre{{overflow:auto;padding:.8em;border-radius:4px;background:var(--line)}}{}</style>{}')

def clean_url(url: str, base: str = '') -> str:
    """:return: the absolute http(s) address with what would end a Markdown link escaped, or '' for other kinds (e.g., javascript:)."""
    url = urllib.parse.urljoin(base, url.strip())
    return urllib.parse.quote(url, safe="%/:=&?~#+!$,;'@*") if url.startswith(('http://', 'https://')) else ''

def clean_text(text: str) -> str:
    """:return: the text on one line, with what Markdown or HTML would read as markup escaped."""
    return re.sub(r'([\\`*_\[\]#])', r'\\\1', html.escape(' '.join(text.split()), quote=False))

def write(path: pathlib.Path, text: str):
    """Writes the file whole or not at all (a run stopped midway leaves the old one)."""
    (part := path.with_name(path.name + '.part')).write_text(text, 'utf-8'); os.replace(part, path)

def article_markdown(page: str | bytes, url: str, is_excerpt: bool) -> str:
    """:return: the article in a web page, or in a feed's or WordPress's HTML (i.e., an excerpt, which may be too short for trafilatura), as Markdown."""
    root = lxml.html.fromstring(page); paragraph_key = lambda text: re.sub(r'\W+', '', re.sub(r'\]\([^)]*\)', '', text)).lower()[:40]  # recognizable both in the page and in the Markdown
    for caption in root.iter('figcaption'): caption.tag = 'p'  # trafilatura drops captions
    for media in list(root.iter('video', 'audio', 'iframe')):  # trafilatura drops media, so they become links
        src = clean_url(media.get('src') or next((s.get('src') for s in media.iter('source') if s.get('src')), ''), url) or url
        link, paragraph = lxml.html.Element('a', href=src), lxml.html.Element('p'); link.text, paragraph.tail = f'{media.tag}: {src}', media.tail; paragraph.append(link); media.getparent().replace(media, paragraph)
    pictures, following = [], []  # each picture's address, description, and the keys of the three paragraphs after it
    for node in reversed(list(root.iter('img', 'p'))):
        if node.tag == 'p': following = [paragraph_key(node.text_content())] + following[:2]; continue
        # lazy loading hides the address in data-src or srcset, and trafilatura keeps only addresses that look like picture files
        srcset = node.get('data-srcset') or node.get('srcset') or next((s.get('srcset') for s in next(node.iterancestors('picture'), node).iter('source') if s.get('srcset')), '')
        src = next((v for name in ('data-src', 'data-lazy-src', 'data-original', 'src') if (v := node.get(name, '').strip()) and not (name == 'src' and LAZY_PICTURE.search(v))), '')
        src, alt = clean_url(src or (srcset.split(',')[-1].split() or [''])[0], url), re.sub(r'[\s\[\]<>\\]+', ' ', node.get('alt', '')); node.attrib.clear(); node.set('alt', alt)
        if src: node.set('src', src + '#.jpg'); pictures.insert(0, (src + '#.jpg', alt, following))
    # a page without an article is only menus and footers, while an excerpt too short for trafilatura is kept as its text and pictures
    excerpt = '\n\n'.join([html.escape(root.text_content().strip(), False)] + [f'![{alt}]({src})' for src, alt, _ in pictures]).strip() if is_excerpt else ''
    article = trafilatura.extract(root, url=url, output_format='markdown', include_images=True, include_links=True, include_tables=True,  # (it escapes "<")
                                  include_formatting=True, favor_recall=True) or excerpt
    lines = ''.join(part if i % 2 else HEADING.sub(lambda h: f'{h[1] or ""}**{h[2] or h[3]}**', part) for i, part in enumerate(CODE.split(article))).split('\n')  # bold lines, so the only headings are ours
    # trafilatura keeps the page's line breaks, so a paragraph's key reads on into the lines after its first
    positions, kept = {k: i for i in reversed(range(len(lines))) if len(k := paragraph_key(' '.join(lines[i:i + 6]))) > 15}, set(re.findall(r'!\[[^\]]*\]\(([^)]*)\)', article))
    for src, alt, keys in pictures:  # trafilatura often drops pictures in figures, so they go back before the paragraph that follows them in the page
        if src not in kept and (i := next((positions[k] for k in keys if k in positions), None)) is not None: kept.add(src); lines[i] = f'\n![{alt}]({src})\n\n{lines[i]}'
    return re.sub(r'!\[[^\]]*\]\([^)]*\)', lambda image: '' if DECORATION.search(image[0]) else image[0], re.sub(r'\n{3,}', '\n\n', '\n'.join(lines))).replace('#.jpg)', ')')

def fullest_article(url: str, page: str | bytes, feed_html: str) -> str:
    """:return: the Markdown of the page's article or of the feed's, whichever is longer (runs in a worker process)."""
    logging.getLogger('trafilatura').setLevel(logging.CRITICAL); articles = ['']
    for source in filter(None, (page, feed_html)):
        with contextlib.suppress(Exception): articles.append(article_markdown(source, url, source is feed_html))  # a page that cannot be read does not fail the run
    return max(articles, key=len)

def main(opml: str) -> list[pathlib.Path]:
    """Saves the new articles of the OPML file's feeds. :return: the .md and .html written."""
    opml_path = pathlib.Path(opml); seen_path = STATE_FOLDER / f'{opml_path.stem}.seen.json'; STATE_FOLDER.mkdir(parents=True, exist_ok=True); running = open(seen_path.with_suffix('.lock'), 'w')
    try: lock(running)  # two runs at once would save the same entries and write the same files
    except OSError: sys.exit(f'Another run is reading {opml_path.name}')
    state = json.loads(seen_path.read_text('utf-8')) if seen_path.exists() else {}
    settings, saved = DEFAULT_SETTINGS | {key: value for key, value in state.get('settings', {}).items() if value is not None}, state.get('feeds', {})  # saved: folder, then feed, then entry ids, newest first
    seen = {entry_id for folder in saved.values() for ids in folder.values() for entry_id in ids}; session = requests.Session(); session.headers['User-Agent'] = USER_AGENT
    for scheme in ('http://', 'https://'): session.mount(scheme, requests.adapters.HTTPAdapter(pool_maxsize=DOWNLOAD_NUM, max_retries=requests.adapters.Retry(1, connect=0, backoff_factor=1, status_forcelist=(502, 503, 504), respect_retry_after_header=False)))
    entry_id, text_length = lambda entry: entry.get('id') or entry.get('link') or entry.get('title'), lambda markup: len(re.sub(r'<[^>]*>', '', markup))
    if cookie_files := [path for folder in FIREFOX_FOLDERS for path in pathlib.Path(folder).expanduser().glob('*/cookies.sqlite')]:
        try:
            with tempfile.TemporaryDirectory() as copy_folder:  # Firefox locks its cookies, so they are read from a copy
                for path in max(cookie_files, key=os.path.getmtime).parent.glob('cookies.sqlite*'): shutil.copy(path, copy_folder)
                with contextlib.closing(sqlite3.connect(pathlib.Path(copy_folder, 'cookies.sqlite'))) as connection:
                    for name, value, host, path, secure in connection.execute('SELECT name, value, host, path, isSecure FROM moz_cookies'): session.cookies.set(name, value, domain=host, path=path, secure=bool(secure))
        except (OSError, sqlite3.Error) as error: print(f'Firefox cookies: {error}')  # pages then download signed out

    def download(url: str, kind: str = '') -> bytes:
        """:return: what the address holds (b'' unless of the kind, e.g., 'html'); raises if it fails or passes the limits."""
        with session.get(url, timeout=15, stream=True) as response:
            response.raise_for_status(); body, end = bytearray(), time.monotonic() + DOWNLOAD_SECONDS
            for chunk in response.iter_content(2**16) if kind in response.headers.get('content-type', kind) else ():
                body += chunk
                if len(body) > DOWNLOAD_BYTES or time.monotonic() > end: raise OSError(f'over {DOWNLOAD_BYTES} bytes or {DOWNLOAD_SECONDS} seconds')
            return bytes(body)
    def feed_entries(folder: str, feed: str, url: str) -> list:
        """:return: the feed's (folder, feed, entry) triples, newest first."""
        try:
            parsed = feedparser.parse(download(url))
            if not parsed.version and not parsed.entries: raise ValueError('not a feed')  # e.g., an error page
        except Exception as error: tqdm.tqdm.write(f'{feed}: {error}'); return []
        wordpress = 'wordpress' in str(parsed.feed.get('generator_detail') or parsed.feed.get('generator') or '').lower()
        for entry in parsed.entries: entry['wordpress'], entry['time'] = wordpress, entry.get('published_parsed') or entry.get('updated_parsed')
        return [(folder, feed, entry) for entry in sorted(parsed.entries, key=lambda entry: tuple(entry['time'] or ()), reverse=True)]
    def fetch_article(entry: dict, feed_html: str) -> str | bytes | None:
        """:return: b'' if the feed holds the full text, else the article from WordPress's API, which is cleaner than the page, if it holds the article (Quanta's does not), else the page's HTML, or b'' for PDFs and the like, or None if the page could not be reached (unlike one its site refuses or lacks, it is worth another try)."""
        url = entry.get('link', ''); slug = urllib.parse.urlsplit(url).path.rstrip('/').rsplit('/', 1)[-1]
        if not url or text_length(feed_html) >= FULL_TEXT_LENGTH: return b''
        with contextlib.suppress(Exception):
            if entry['wordpress'] and slug and text_length(content := json.loads(download(f'{urllib.parse.urljoin(url, "/")}wp-json/wp/v2/posts?slug={slug}&_fields=content'))[0]['content']['rendered']) >= FULL_TEXT_LENGTH: return content
        try: return download(url, 'html')
        except Exception as error: status = getattr(getattr(error, 'response', None), 'status_code', 0); return b'' if 400 <= status < 500 and status != 429 else None

    feeds = [('Feeds' if outline.get('xmlUrl') else outline.get('text') or 'Feeds', feed.get('text') or feed.get('title') or feed.get('xmlUrl'), feed.get('xmlUrl'))
             for outline in xml.etree.ElementTree.parse(opml_path).find('body') for feed in outline.iter('outline') if feed.get('xmlUrl')]
    new = [item for item in itertools.chain.from_iterable(tqdm.contrib.concurrent.thread_map(feed_entries, *zip(*feeds), max_workers=DOWNLOAD_NUM, desc='Feeds'))
           if (key := entry_id(item[2])) not in seen and not seen.add(key)]  # not saved before, nor twice now (feeds may share entries)
    links, feed_htmls = [clean_url(entry.get('link', '')) for *_, entry in new], [(entry.get('content') or [{}])[0].get('value') or entry.get('summary', '') for *_, entry in new]
    pages = tqdm.contrib.concurrent.thread_map(fetch_article, [entry for *_, entry in new], feed_htmls, max_workers=DOWNLOAD_NUM, desc='Downloads')
    jobs, articles, alone, bar = list(zip(links, pages, feed_htmls)), [], False, tqdm.tqdm(total=len(new), desc='Articles')
    while len(articles) < len(jobs):  # extraction is the slow part, so it runs on every CPU core; a page that crashes its process ends them all, so the rest go one at a time until the page that crashes, which gets no article
        try:
            with concurrent.futures.ProcessPoolExecutor(1 if alone else None) as pool:
                for article in pool.map(fullest_article, *zip(*jobs[len(articles):]), chunksize=1 if alone else 4): articles.append(article); bar.update()
        except concurrent.futures.BrokenExecutor: articles += [''] * alone; bar.update(alone); alone = not alone
    bar.close()
    slugs, anchors, toc, markdown = {}, [], [], []  # anchors: the headings', in order; toc: the contents, a Markdown list that viewers applying the CSS show as the sidebar
    def add_heading(level: int, title: str, link: str = '', count: str = ''):
        """Adds a heading and its line in the contents, which links to the anchor GitHub and VS Code give the heading."""
        title = clean_text(title) or '(untitled)'; slug = re.sub(r'[^\w\- ]', '', html.unescape(title).lower()).replace(' ', '-'); repeat = slugs[slug] = slugs.get(slug, -1) + 1; slug += f'-{repeat}' * bool(repeat); anchors.append(slug)
        markdown.append(f'\n{"#" * level} ' + (f'[{title}]({link})' if link else title) + '\n'); toc.append(f'{"  " * (level - 1)}- [{title}](#{slug}){count}')
    for folder, folder_items in itertools.groupby(zip(new, links, articles), lambda item: item[0][0]):
        add_heading(1, folder)
        for feed, feed_items in itertools.groupby(folder_items, lambda item: item[0][1]):
            feed_items = list(feed_items); add_heading(2, feed, count=f' ({len(feed_items)})')
            for (*_, entry), link, article in feed_items:  # each entry: a line, its heading, its byline (the UTC time or "undated", then the authors), and its article
                markdown.append('\n---\n'); add_heading(3, entry.get('title') or '', link); byline = ' · '.join(filter(None, ['{:04}-{:02}-{:02}T{:02}:{:02}Z'.format(*entry['time']) if entry['time'] else 'undated', ', '.join(a['name'] for a in entry.get('authors', []) if a.get('name'))]))
                markdown.append(f'\n*{clean_text(byline)}*\n\n{article}\n')
    title = f'{opml_path.stem}_{time.strftime("%Y%m%d%H%M")}'; layout = f'<style>{CSS}{"".join(rule.format(settings[key]) for key, rule in SETTING_CSS.items() if settings[key] not in (None, "system"))}</style>\n<script>{JS}</script>'  # the title is named after the OPML file; the layout dresses the plain Markdown up where viewers apply CSS and run scripts
    (output_folder := pathlib.Path(settings['output_folder']).expanduser()).mkdir(parents=True, exist_ok=True); outputs = [output_folder / (opml_path.stem + suffix) for suffix in ('.md', '.html')]
    parts = [f'**{title}**\n\n' + '\n'.join(toc) + '\n', *markdown] if new else [f'**{title}**\n\nNo new items.\n']  # plain Markdown; the parts end in blank lines, so they render apart, which shows progress
    write(outputs[0], ''.join(parts) + f'\n<!-- layout and keys, for viewers that apply CSS and run scripts -->\n{layout}\n' * bool(new)); renderer = markdown_it.MarkdownIt('commonmark', {'html': True}).enable(['table', 'strikethrough'])
    ids = iter(anchors); body = re.sub(r'<h([123])>', lambda h: f'<h{h[1]} id="{slug}">' if (slug := next(ids, None)) else h[0], ''.join(map(renderer.render, tqdm.tqdm(parts, desc='Page')))).replace('<img ', '<img loading="lazy" ').replace('<a href="#', '<a target=_self href="#')  # the contents' anchors, as GitHub and VS Code make them, which open in place
    write(outputs[1], PAGE.format('<base target=_blank>' * bool(settings['new_tab']), html.escape(title), '' if new else 'body{display:grid;place-content:center;min-height:100vh;margin:0;text-align:center}', body + layout * bool(new)))
    if new and settings['archive_mb']:  # a page's two files share a name, so they are kept or go together
        (archive := output_folder / 'archive').mkdir(exist_ok=True); size = 0
        for path in outputs: shutil.copy2(path, archive / f'{title}{path.suffix}')
        for _, page in itertools.groupby(sorted(archive.glob(f'{opml_path.stem}_{"[0-9]" * 12}.*'), reverse=True), lambda path: path.stem):  # newest first, by the times in the names
            page = list(page); size += sum(path.stat().st_size for path in page)
            for path in page if size > settings['archive_mb'] * 2**20 else (): path.unlink()
    retry = {key for (*_, entry), page in zip(new, pages) if page is None and (key := entry_id(entry)) and key not in state.get('retry', [])}  # entries whose pages could not be reached are not saved, so the next run shows them again, with their pages if it reaches them, and saves them either way
    for (folder, feed), items in itertools.groupby(new, lambda item: item[:2]): saved.setdefault(folder, {}).setdefault(feed, [])[:0] = [key for *_, entry in items if (key := entry_id(entry)) and key not in retry]  # newest first
    write(seen_path, json.dumps({'settings': settings, 'feeds': saved, 'retry': sorted(retry)}, indent=1, ensure_ascii=False))
    print(f'{len(new)} new items' + f' ({len(retry)} to try again next time)' * bool(retry), *(path.resolve().as_uri() for path in outputs), sep='\n')  # terminals make file:// addresses clickable
    return outputs

if __name__ == '__main__': main(sys.argv[1])  # worker processes import this file, so main must not run then
