# rss2md
A very simple RSS "reader" which saves new articles (including their full contents) in fancy .md and .html files, both supporting light/dark modes, collapsible folders/feeds/items, resizable sidebar TOC, and keyboard shortcuts (r to mark as read, e to collapse sections, t to switch between 1 and 3 pane views, y to change the auto-collapse/mark-as-read modes, \` to open the sidebar, 1/2 to scroll within an article, q/w move between articles, a/s between feeds, and 3/4 between folders).
Outputs also look nice when opened on small phone screens, check out the samples in `./samples/`!

Usage: `python rss2md.py <path-to-opml>`

<center>

![Produces fancy .html outputs which support keyboard shortcuts and collapsing folders/feeds/items.](samples/feeds_sample_WebLightTwoPane.png)

![Supports one-, two-, and three- pane views.](samples/feeds_sample_WebLightThreePane.png)

![Produces fancy .md outputs which match the features of the .html outputs.](samples/feeds_sample_MarkdownLightTwoPane.png)

![Follows system's light/dark mode.](samples/feeds_sample_WebDarkThreePane.png)

</center>
