// Numerical illustration. The two energy signs have separate proofs in Lean.
(() => {
  const element = id => document.getElementById("stellar-" + id);
  const first = element("first");
  const reverse = element("reverse");
  const reset = element("reset");

  function acceleration(radius, loss) {
    return 1 / radius ** 3 - (1 - loss) / radius ** 2;
  }

  // Fourth-order Runge-Kutta. End every leg exactly at its rate change.
  function twiceEnergy(percent) {
    let r = 1, p = 0, q = 0;
    const legs = [[percent / 100, 1], [Math.PI - 0.6, 0], [(60 - percent) / 100, 1]];
    for (const [duration, rate] of legs) {
      const steps = Math.max(1, Math.ceil(duration * 100));
      const h = duration / steps;
      const dq = h * rate;
      for (let j = 0; j < steps; j++) {
        const a = acceleration(r, q);
        const p2 = p + h * a / 2;
        const b = acceleration(r + h * p / 2, q + dq / 2);
        const p3 = p + h * b / 2;
        const c = acceleration(r + h * p2 / 2, q + dq / 2);
        const p4 = p + h * c;
        const d = acceleration(r + h * p3, q + dq);
        r += h * (p + 2*p2 + 2*p3 + p4) / 6;
        p += h * (a + 2*b + 2*c + d) / 6;
        q += dq;
      }
    }
    return p*p + 1 / (r*r) - 0.8 / r;
  }

  const energies = Array.from({ length: 61 }, (_, i) => twiceEnergy(i));
  element("curve").setAttribute("points",
    energies.map((e, i) => (10 * i) + "," + (200 - 1000 * e).toFixed(4)).join(" "));

  function update() {
    const a = Number(first.value);
    const b = 60 - a;
    const split = a + "% then " + b + "%";
    first.setAttribute("aria-valuetext", split);
    element("split").textContent = split;
    element("early").style.width = a / Math.PI + "%";
    element("late").style.width = b / Math.PI + "%";

    const e = energies[a];
    const x = (100 * a / 60) + "%";
    const y = (80 - 400 * e) + "%";
    const stem = element("stem");
    const point = element("point");
    stem.style.left = point.style.left = x;
    stem.style.height = point.style.top = y;
    const sign = e < 0 ? "−" : "+";
    const outcome = e < 0 ? "The planet stays bound." : "The planet escapes.";
    element("outcome").textContent = "Simulation · " + outcome + "  2E ≈ " + sign + Math.abs(e).toFixed(5);
  }

  first.addEventListener("input", update);
  reverse.addEventListener("click", () => {
    first.value = String(60 - Number(first.value));
    update();
  });
  reset.addEventListener("click", () => {
    first.value = "15";
    update();
  });
  first.disabled = reverse.disabled = reset.disabled = false;
  update();
  document.getElementById("experiment").hidden = false;
})();
