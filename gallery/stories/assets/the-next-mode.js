(() => {
  const part = name => document.getElementById("shaping-" + name);
  const slider = part("input");
  // Each step adds 0.1% to 5π/3. The half-width of the idle gap is π − T/2.
  function amplitude(step) {
    const a = Math.PI * (200 - step) / 1200;
    return 2 * Math.sin(2 * a - Math.PI / 4) / Math.sin(Math.PI / 4 - a);
  }

  // Sample the closed form for the line. Evaluate the selected point directly.
  const x = step => 400 * step / 50;
  const y = step => 180 * (1 - amplitude(step) / 2);
  const curve = [];
  for (let step = 0; step <= 50; step++) {
    curve.push(x(step) + " " + y(step));
  }
  part("curve").setAttribute("d", "M" + curve.join(" L"));

  function show() {
    const step = Number(slider.value);
    const value = (step / 10).toFixed(1) + "%";
    const result = amplitude(step).toFixed(3);
    part("value").textContent = value;
    part("result").textContent = result;
    part("point").setAttribute("style", "left:" + x(step) / 4 + "%;top:" + y(step) / 1.8 + "%");
    part("rule").setAttribute("d", "M" + x(step) + " 180V" + y(step));
    const message = value + " extra time, least amplitude " + result;
    slider.setAttribute("aria-valuetext", message);
    return message;
  }

  slider.addEventListener("input", show);
  for (const [button, step] of [["start", "0"], ["end", "50"], ["reset", "10"]]) {
    part(button).addEventListener("click", () => {
      slider.value = step;
      part("status").textContent = show();
    });
  }
  show();
  part("demo").hidden = false;
})();
