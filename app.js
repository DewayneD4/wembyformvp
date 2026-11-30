(function () {
  "use strict";

  function compareValues(a, b, type, dir) {
    var mult = dir === "asc" ? 1 : -1;
    if (type === "number") {
      var an = parseFloat(a);
      var bn = parseFloat(b);
      if (isNaN(an) && isNaN(bn)) return 0;
      if (isNaN(an)) return 1;
      if (isNaN(bn)) return -1;
      if (an === bn) return 0;
      return an < bn ? -1 * mult : 1 * mult;
    }
    var as = (a || "").toString();
    var bs = (b || "").toString();
    return as.localeCompare(bs, "en", { sensitivity: "base" }) * mult;
  }

  function indicator(dir) {
    return dir === "asc" ? "▲" : "▼";
  }

  function clearSortState(table) {
    var ths = table.querySelectorAll("thead th");
    for (var i = 0; i < ths.length; i++) {
      ths[i].removeAttribute("aria-sort");
      var ind = ths[i].querySelector(".sort-ind");
      if (ind) ind.textContent = "↕";
    }
  }

  function sortTable(table, th, opts) {
    var key = th.getAttribute("data-sort");
    var type = th.getAttribute("data-type") || "text";
    var current = th.getAttribute("aria-sort");
    var dir;
    if (opts && opts.dir) {
      dir = opts.dir;
    } else if (current === "descending") {
      dir = "asc";
    } else if (current === "ascending") {
      dir = "desc";
    } else {
      dir = th.getAttribute("data-default-dir") || (type === "number" ? "desc" : "asc");
    }

    var tbody = table.querySelector("tbody");
    var rows = Array.prototype.slice.call(tbody.querySelectorAll("tr"));
    rows.sort(function (ra, rb) {
      var ca = ra.querySelector('[data-key="' + key + '"]');
      var cb = rb.querySelector('[data-key="' + key + '"]');
      var va = ca ? ca.getAttribute("data-val") : "";
      var vb = cb ? cb.getAttribute("data-val") : "";
      var primary = compareValues(va, vb, type, dir);
      if (primary !== 0) return primary;
      var na = ra.querySelector('[data-key="name"]');
      var nb = rb.querySelector('[data-key="name"]');
      return compareValues(
        na ? na.getAttribute("data-val") : "",
        nb ? nb.getAttribute("data-val") : "",
        "text",
        "asc"
      );
    });
    for (var i = 0; i < rows.length; i++) tbody.appendChild(rows[i]);

    clearSortState(table);
    th.setAttribute("aria-sort", dir === "asc" ? "ascending" : "descending");
    var ind = th.querySelector(".sort-ind");
    if (ind) ind.textContent = indicator(dir);
  }

  function enhanceTable(table) {
    var ths = table.querySelectorAll("thead th[data-sort]");
    for (var i = 0; i < ths.length; i++) {
      (function (th) {
        var label = (th.getAttribute("data-label") || th.textContent || "").trim();
        var btn = document.createElement("button");
        btn.type = "button";
        btn.innerHTML =
          '<span>' + label + '</span><span class="sort-ind" aria-hidden="true">↕</span>';
        th.textContent = "";
        th.appendChild(btn);
        btn.addEventListener("click", function () {
          sortTable(table, th, null);
        });
      })(ths[i]);
    }

    var defaultKey = table.getAttribute("data-default-sort");
    var defaultDir = table.getAttribute("data-default-dir") || "desc";
    if (defaultKey) {
      var defTh = table.querySelector('thead th[data-sort="' + defaultKey + '"]');
      if (defTh) sortTable(table, defTh, { dir: defaultDir });
    }
  }

  function enhanceToggle(button) {
    var tableId = button.getAttribute("data-table");
    var table = document.getElementById(tableId);
    if (!table) return;
    var collapsedLabel = button.getAttribute("data-collapsed-label") || "Show top 100";
    var expandedLabel = button.getAttribute("data-expanded-label") || "Show top 10";

    function sync() {
      var expanded = table.getAttribute("data-expanded") === "true";
      button.textContent = expanded ? expandedLabel : collapsedLabel;
      button.setAttribute("aria-expanded", expanded ? "true" : "false");
    }

    button.addEventListener("click", function () {
      if (table.getAttribute("data-expanded") === "true") {
        table.removeAttribute("data-expanded");
      } else {
        table.setAttribute("data-expanded", "true");
      }
      sync();
    });
    sync();
  }

  function init() {
    var tables = document.querySelectorAll("table.sortable");
    for (var i = 0; i < tables.length; i++) enhanceTable(tables[i]);
    var toggles = document.querySelectorAll("button.table-toggle");
    for (var j = 0; j < toggles.length; j++) enhanceToggle(toggles[j]);
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
