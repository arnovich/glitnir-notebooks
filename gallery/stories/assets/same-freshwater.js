(() => {
  const part = name => document.getElementById("salt-" + name);
  const slider = part("time");
  const r = 2 * Math.atan(0.5);

  // Durations are in multiples of r. Each pair gives a duration and √q.
  const schedules = {
    middle: [[1, 0.5], [1, 1], [1, 0.5]],
    edges: [[0.5, 1], [2, 0.5], [0.5, 1]],
  };

  function afterRelease(x, elapsed) {
    // At baseline x' = x² − 1 until flow reaches zero at x = 4.
    if (x < 1) return Math.tanh(Math.atanh(x) - elapsed);
    const ratio = (x - 1) / (x + 1);
    const crossing = Math.log((3 / 5) / ratio) / 2;
    if (elapsed <= crossing) {
      const current = ratio * Math.exp(2 * elapsed);
      return (1 + current) / (1 - current);
    }
    // Beyond zero flow the absolute value changes the equation to x' = 31 − x².
    const root = Math.sqrt(31);
    return root * Math.tanh(Math.atanh(4 / root) + root * (elapsed - crossing));
  }

  function salinity(schedule, step) {
    const time = step / 100;
    let remaining = time;
    let x = -1;
    for (const [duration, v] of schedule) {
      if (remaining <= 0) break;
      x = v * Math.tan(Math.atan(x / v) + v * r * Math.min(remaining, duration));
      remaining -= duration;
    }
    if (time > 3) x = afterRelease(x, (time - 3) * r);
    return (x + 4) / 8;
  }

  // The graph and the slider use the same samples. The vertical scale runs from 1.25 to 0.25.
  const y = value => (1.25 - value) * 240;
  const curves = {};
  for (const [order, schedule] of Object.entries(schedules)) {
    const values = Array.from({ length: 601 }, (_, i) => salinity(schedule, i));
    curves[order] = values;
    const points = values.map((value, i) => i + " " + y(value).toFixed(3));
    part(order + "-curve").setAttribute("d", "M" + points.join(" L"));
  }

  function show() {
    const step = Number(slider.value);
    const time = (step / 100).toFixed(2) + "r";
    part("clock").textContent = time;
    part("rule").setAttribute("d", "M" + step + " 0V240");
    for (const [order, values] of Object.entries(curves)) {
      part(order + "-value").textContent = values[step].toFixed(4);
      const dot = part(order + "-dot");
      dot.style.left = step / 6 + "%";
      dot.style.top = y(values[step]) / 2.4 + "%";
    }
    let outcome;
    if (step < 300) outcome = "During the pulse. Both forward. The inputs return to baseline at 3r.";
    else if (step === 300) outcome = "At release. Both forward, on opposite sides of 5/8.";
    else if (curves.middle[step] < 1) outcome = "Both forward. The high-middle current is slowing toward zero.";
    else outcome = "The high-middle current has reversed. The high-edges current is recovering.";
    part("outcome").textContent = outcome;
    const message = time + ". Salinity contrast Y. High middle " + curves.middle[step].toFixed(4) +
      ". High edges " + curves.edges[step].toFixed(4) + ". " + outcome;
    slider.setAttribute("aria-valuetext", message);
    return message;
  }

  slider.addEventListener("input", show);
  for (const [button, step] of [["start", "0"], ["release", "300"], ["later", "600"]]) {
    part(button).addEventListener("click", () => {
      slider.value = step;
      part("status").textContent = show();
    });
  }
  show();
  part("demo").hidden = false;
})();
