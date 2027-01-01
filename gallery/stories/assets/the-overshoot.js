(() => {
  const part = name => document.getElementById("overshoot-" + name);
  const slider = part("input");
  const target = 2, sites = 2, pairing = 10, end = 30, steps = 7200;

  // All loss, binding and sensing rates are one. Production is given by `supply`.
  function rates([x, y, c, a, b], supply) {
    const bind = y * (sites - c) - c;
    const pair = pairing * a * b;
    return [supply(a) - x, x - y - bind, bind, target - pair, y - pair];
  }

  // Fixed-step fourth-order Runge–Kutta from rest, with the sites still empty.
  function run(supply, a) {
    const h = end / steps, curve = [];
    let s = [target, target, 0, a, target / (pairing * a)];
    let low = target, high = target;
    const ahead = (d, by) => s.map((v, i) => v + by * d[i]);
    for (let n = 0; n <= steps; n++) {
      low = Math.min(low, s[1]);
      high = Math.max(high, s[1]);
      if (n % 20 === 0) curve.push((400 * n / steps).toFixed(1) + " " + (45 * (4 - s[1])).toFixed(2));
      const p = rates(s, supply), q = rates(ahead(p, h / 2), supply);
      const u = rates(ahead(q, h / 2), supply), v = rates(ahead(u, h), supply);
      s = s.map((w, i) => w + h * (p[i] + 2 * q[i] + 2 * u[i] + v[i]) / 6);
    }
    return {path: "M" + curve.join(" L"), low: low.toFixed(2), high: high.toFixed(2)};
  }

  function show() {
    const gain = Number(slider.value);
    const {path, low, high} = run(a => gain * a, target / gain);
    part("curve").setAttribute("d", path);
    part("value").textContent = gain.toFixed(1);
    part("low").textContent = low;
    part("high").textContent = high;
    const message = "Gain " + gain.toFixed(1) + ". Output falls to " + low + " and rises to " + high + ". The target is 2.";
    slider.setAttribute("aria-valuetext", message);
    return message;
  }

  slider.addEventListener("input", show);
  for (const [button, gain] of [["gentle", "0.2"], ["middle", "1"], ["strong", "4"]]) {
    part(button).addEventListener("click", () => {
      slider.value = gain;
      part("status").textContent = show();
    });
  }
  // The pair of controller species plays no part when the supply is constant.
  part("constant").setAttribute("d", run(() => target, 1).path);
  show();
  part("demo").hidden = false;
})();
