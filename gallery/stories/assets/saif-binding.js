(() => {
  "use strict";
  const get = id => document.getElementById(id);
  // Illustrative samples. Each main row gives elapsed time, free and bound output.
  // Zoom rows give elapsed time and the free margin above 1.8 in millionths.
  const runs = JSON.parse(get("numbers").textContent);
  const color = { free: "#005dbb", bound: "#774795", total: "#00715e", late: "#ad410d", muted: "#4d5c6e" };
  const labels = [
    "In the numerical solution, the total is inside the band at the free minimum, about 0.548 units after loading. Later it rises above 2.2.",
    "This earlier switch keeps free output in band. The numerical minimum is only about 22 millionths above 1.8.",
    "This later switch lets free output dip below the band. The numerical minimum is about 26 millionths below 1.8.",
  ];
  let selected = 0;
  let index = runs[0].dip;
  let comparison = 200;
  const numbers = [get("time"), get("fine")];
  const plots = [get("overview"), get("zoom")];
  const signed = n => (n < 0 ? "−" : n > 0 ? "+" : "") + Math.abs(n).toFixed(1);
  const describe = n => Math.abs(n).toFixed(1) + (n < 0 ? " below" : " above");
  // Only the drawing coordinates are rounded to a thousandth of a pixel.
  const rd = n => +n.toFixed(3);

  const dashPattern = dash => (dash ? ` stroke-dasharray="${dash}"` : "");

  function line(x1, y1, x2, y2, stroke, width = 1, dash = "") {
    return `<line x1="${rd(x1)}" y1="${rd(y1)}" x2="${rd(x2)}" y2="${rd(y2)}"
      stroke="${stroke}" stroke-width="${width}"${dashPattern(dash)}/>`;
  }

  function text(x, y, value, anchor = "middle", size = 13, fill = color.muted, bold = false) {
    return `<text x="${rd(x)}" y="${rd(y)}" fill="${fill}" font-size="${size}"
      font-weight="${bold ? 570 : 420}" text-anchor="${anchor}">${value}</text>`;
  }

  function geometry(w, fine) {
    const narrow = w < 460;
    const h = fine ? (narrow ? 232 : 230) : narrow ? 258 : 290;
    const l = narrow ? 38 : 49,
      r = w - (fine ? 23 : 14),
      t = 13,
      b = h - 48;
    const x0 = fine ? 0.545 : 0,
      x1 = fine ? 0.585 : 5;
    const lo = fine ? -40 : 0,
      hi = fine ? 100 : 3.4;
    const x = s => l + ((r - l) * (s - x0)) / (x1 - x0),
      y = v => b - ((b - t) * (v - lo)) / (hi - lo);
    return { w, h, l, r, t, b, x, y, x0, x1, narrow };
  }

  function marker(x, y, key) {
    const stroke = `stroke="#fff" stroke-width="1.7" fill="${color[key]}"`;
    if (key === "late" || key === "total") {
      return `<rect x="${rd(x - 4.9)}" y="${rd(y - 4.9)}" width="9.8" height="9.8" rx="1.2" ${stroke}/>`;
    }
    if (key === "bound") {
      return `<path d="M${rd(x)} ${rd(y - 6)}l6 6 -6 6 -6 -6Z" ${stroke}/>`;
    }
    return `<circle cx="${rd(x)}" cy="${rd(y)}" r="5.2" ${stroke}/>`;
  }

  function cursor(g, fine, run, i) {
    const { x, y, t, b } = g;
    const [s, a, c] = fine ? runs[1].zoom[i] : run.main[i];
    const px = x(s);
    const v = line(px, t, px, b, "#657385", 1.3, "3 3");
    if (fine) return v + marker(px, y(a), "free") + marker(px, y(runs[2].zoom[i][1]), "late");
    return v + marker(px, y(a + c), "total") + marker(px, y(c), "bound") + marker(px, y(a), "free");
  }

  function graph(width, fine, run, i) {
    const g = geometry(width, fine),
      { w, h, l, r, t, b, x, y, narrow } = g;
    const size = narrow ? 11.2 : 13;
    const alt = fine
      ? "Estimated distance of free output from 1.8 in millionths. At capacity 0.345 the later switch goes below zero."
      : "Estimated free, bound and total output for capacity " +
        run.load +
        " at time " +
        run.tau +
        ". The band is from 1.8 to 2.2.";
    const out = [
      `<svg xmlns="http://www.w3.org/2000/svg" role="img" aria-label="${alt}"
      viewBox="0 0 ${w} ${h}" font-family="Inter,system-ui,sans-serif">`,
    ];
    const yTicks = fine ? [-25, 0, 25, 50, 75, 100] : [0, 1, 1.8, 2.2, 3];
    const xTicks = fine ? [0.545, 0.555, 0.565, 0.575, 0.585] : [0, 1, 2, 3, 4, 5];
    const tint = fine ? "#fff1e9" : "#e6f1fc";
    const top = y(fine ? 0 : 2.2),
      bottom = y(fine ? -40 : 1.8);
    out.push(`<rect x="${l}" y="${rd(top)}" width="${r - l}" height="${rd(bottom - top)}" fill="${tint}"/>`);
    for (const k of xTicks) {
      out.push(line(x(k), t, x(k), b, "#e8ebee", 0.95));
      out.push(text(x(k), b + 18, fine ? k.toFixed(3) : k, "middle", size));
    }
    for (const k of yTicks) {
      const edge = fine ? k === 0 : k === 1.8 || k === 2.2;
      out.push(line(l, y(k), r, y(k), edge ? "#95a8ba" : "#dce2e7", edge ? 1.2 : 1, edge ? "5 3" : ""));
      const n = k < 0 ? "−" + Math.abs(k) : fine && k > 0 ? "+" + k : k;
      out.push(text(l - 8, y(k) + 4, n, "end", size, edge ? "#243c57" : color.muted, edge));
    }
    out.push(line(l, t, l, b, "#94a2b3"), line(l, b, r, b, "#94a2b3"));
    out.push(text((l + r) / 2, h - 5, "Time since loading", "middle", narrow ? 12 : 13.5, "#394a60", true));
    function path(key, points, project, strokeWidth, dash) {
      const shape = points
        .map((row, j) => (j ? "L" : "M") + rd(x(row[0])) + " " + rd(y(project(row))))
        .join("");
      out.push(`<path data-series="${key}" d="${shape}" fill="none" stroke="${color[key]}"
        stroke-linecap="round" stroke-linejoin="round" stroke-width="${strokeWidth}"${dashPattern(dash)}/>`);
    }
    if (fine) {
      path("free", runs[1].zoom, row => row[1], 2.65);
      path("late", runs[2].zoom, row => row[1], 2.8, "7 4");
    } else {
      path("total", run.main, row => row[1] + row[2], 2.85, "9 4.5");
      path("bound", run.main, row => row[2], 3.05, ".6 5.1");
      path("free", run.main, row => row[1], 2.95);
    }
    out.push('<g class="cursor">' + cursor(g, fine, run, i) + "</g></svg>");
    return out.join("");
  }

  function draw(idx) {
    const host = plots[idx];
    if (host.clientWidth > 180)
      host.innerHTML = graph(host.clientWidth, idx === 1, runs[selected], idx === 1 ? comparison : index);
  }

  function update(idx) {
    const fine = idx === 1;
    const input = numbers[idx],
      run = runs[selected],
      host = plots[idx];
    let spoken;
    if (fine) {
      input.value = comparison;
      const [s, a] = runs[1].zoom[comparison],
        b = runs[2].zoom[comparison][1];
      get("fineTime").textContent = s.toFixed(4);
      get("early").textContent = signed(a);
      get("late").textContent = signed(b);
      spoken =
        "Time " +
        s.toFixed(4) +
        ", millionths from 1.8, switch at 15.6 is " +
        describe(a) +
        ", switch at 15.8 is " +
        describe(b);
    } else {
      input.value = index;
      const [s, y, c] = run.main[index];
      get("elapsed").textContent = s.toFixed(5);
      get("y").textContent = y.toFixed(6);
      get("c").textContent = c.toFixed(6);
      get("sum").textContent = (y + c).toFixed(6);
      spoken =
        "Time " +
        s.toFixed(5) +
        ", free " +
        y.toFixed(6) +
        ", bound " +
        c.toFixed(6) +
        ", total " +
        (y + c).toFixed(6);
    }
    input.setAttribute("aria-valuetext", spoken);
    const target = host.querySelector(".cursor");
    if (target)
      target.innerHTML = cursor(geometry(host.clientWidth, fine), fine, run, fine ? comparison : index);
  }

  function locate(idx, i) {
    if (idx) comparison = i;
    else index = i;
    update(idx);
  }

  function pick(idx, event) {
    const rect = plots[idx].getBoundingClientRect();
    const g = geometry(plots[idx].clientWidth, idx === 1);
    const u = Math.max(0, Math.min(1, (event.clientX - rect.left - g.l) / (g.r - g.l)));
    const s = g.x0 + u * (g.x1 - g.x0);
    const rows = idx ? runs[1].zoom : runs[selected].main;
    // The sample grid includes an extra point at the estimated minimum.
    let low = 0,
      high = rows.length - 1;
    while (high - low > 1) {
      const mid = (high + low) >> 1;
      if (rows[mid][0] < s) low = mid;
      else high = mid;
    }
    locate(idx, s - rows[low][0] < rows[high][0] - s ? low : high);
  }

  function choose(i) {
    selected = i;
    const run = runs[selected];
    index = run.dip;
    get("caseNote").textContent = labels[i];
    get("zoomLink").hidden = i === 0;
    draw(0);
    update(0);
  }
  for (const item of document.querySelectorAll('input[name="run"]')) {
    item.addEventListener("change", () => choose(+item.value));
  }
  for (let i = 0; i < 2; ++i) {
    numbers[i].addEventListener("input", () => locate(i, +numbers[i].value));
    plots[i].addEventListener("pointerdown", e => {
      if (e.isPrimary && e.button === 0) pick(i, e);
    });
    plots[i].addEventListener("pointermove", e => {
      if (e.isPrimary && e.buttons === 1) pick(i, e);
    });
  }
  get("dip").addEventListener("click", () => locate(0, runs[selected].dip));
  get("middle").addEventListener("click", () => locate(1, 200));
  function redraw() {
    draw(0);
    draw(1);
  }
  window.addEventListener("resize", redraw);
  document.querySelector(".research-note").classList.add("binding-ready");
  try {
    choose(+document.querySelector('input[name="run"]:checked').value);
    draw(1);
    update(1);
    if ("ResizeObserver" in window) {
      const observer = new ResizeObserver(redraw);
      for (const host of plots) observer.observe(host);
    }
  } catch (e) {
    document.querySelector(".research-note").classList.remove("binding-ready");
    throw e;
  }
})();
