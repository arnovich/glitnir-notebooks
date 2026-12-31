(() => {
  const part = name => document.getElementById("unequal-" + name);
  const slider = part("input");
  function population(step) {
    const z = Math.min(step / 100, 4.2);
    return 4 * 0.2 * z / (4.2 + z) ** 2;
  }

  // Sample the closed form for the line. Evaluate the selected point directly.
  const x = step => 400 * (step - 20) / 800;
  const y = step => 180 * (1 - population(step) / 0.05);
  const curve = [];
  for (let step = 20; step <= 820; step++) {
    curve.push(x(step) + " " + y(step));
  }
  part("curve").setAttribute("d", "M" + curve.join(" L"));

  function show() {
    const step = Number(slider.value);
    const value = (step / 100).toFixed(2);
    const result = (100 * population(step)).toFixed(3) + "%";
    part("value").textContent = value;
    part("result").textContent = result;
    part("point").setAttribute("style", "left:" + x(step) / 4 + "%;top:" + y(step) / 1.8 + "%");
    part("rule").setAttribute("d", "M" + x(step) + " 180V" + y(step));
    slider.setAttribute("aria-valuetext", value + ", Limiting population " + result);
  }

  slider.addEventListener("input", show);
  part("edge").addEventListener("click", () => { slider.value = "420"; show(); });
  part("reset").addEventListener("click", () => { slider.value = "538"; show(); });
  show();
  part("demo").hidden = false;
})();
