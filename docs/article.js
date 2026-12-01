// The article furniture of index.html: the numbered contents (a column at the
// left on wide screens, a bar at the top on narrow ones), the citation cards,
// and the quoted Lean statements (highlighted with layers.js's leanHL, one line
// at a time so that a line can be marked).
(function () {
  "use strict";

  // ---- quoted Lean -------------------------------------------------------
  function esc(t) {
    return t.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  }
  var hl = window.leanHL || esc;
  Array.prototype.forEach.call(document.querySelectorAll("pre.lean-src > code"), function (code) {
    var mark = code.parentNode.getAttribute("data-mark");
    code.innerHTML = code.textContent.split("\n").map(function (line) {
      var on = mark && line.indexOf(mark) >= 0;
      return '<span class="line' + (on ? " mark" : "") + '">' + hl(line) + "</span>";
    }).join("\n");
  });

  // ---- contents ------------------------------------------------------------
  var heads = Array.prototype.slice.call(document.querySelectorAll("article > section:not(.references) > h2[id]"));
  var toc = document.querySelector("nav.toc");
  var bar = document.querySelector("details.chapter-bar");
  function two(i) { return (i < 9 ? "0" : "") + (i + 1); }
  function item(h, i) {
    return '<li><a href="#' + h.id + '" data-for="' + h.id + '"><span class="number">' + two(i) +
      "</span><span>" + h.textContent + "</span></a></li>";
  }
  var items = heads.map(item).join("");
  if (toc) toc.innerHTML = '<p class="toc-label">Contents</p><ol>' + items + "</ol>";
  if (bar) {
    bar.querySelector("ol").innerHTML = items;
    bar.addEventListener("click", function (e) { if (e.target.closest("a")) bar.open = false; });
  }
  var summary = bar && bar.querySelector("summary");

  var current = null;
  function update() {
    var y = window.innerHeight * 0.3, on = null;
    heads.forEach(function (h) { if (h.getBoundingClientRect().top < y) on = h; });
    if (on === current) return;
    current = on;
    Array.prototype.forEach.call(document.querySelectorAll("a[data-for]"), function (a) {
      a.classList.toggle("active", !!on && a.getAttribute("data-for") === on.id);
    });
    if (summary) {
      summary.innerHTML = on
        ? 'Chapter <span class="current">' + two(heads.indexOf(on)) + ": " + esc(on.textContent) + "</span>"
        : "Contents";
    }
    // the left column appears once the reader is past the title
    if (toc) toc.classList.toggle("shown", window.scrollY > 200);
  }
  window.addEventListener("scroll", update, { passive: true });
  window.addEventListener("resize", update);
  update();

  // ---- citation cards: hover where there is a pointer, a tap elsewhere ------
  document.addEventListener("click", function (e) {
    var c = e.target.closest && e.target.closest("a.cite");
    Array.prototype.forEach.call(document.querySelectorAll("a.cite.open"), function (o) {
      if (o !== c) o.classList.remove("open");
    });
    if (c && !c.classList.contains("open") && !window.matchMedia("(hover: hover)").matches) {
      e.preventDefault();
      c.classList.add("open");
    }
  });
})();
