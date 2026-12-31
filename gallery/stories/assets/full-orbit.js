// The near-period construction. All lengths are in physical time.
(() => {
  const part = name => document.getElementById("orbit-" + name);
  const slider = part("h");
  const reset = part("reset");
  const period = 2 * Math.PI;

  function update() {
    const h = Number(slider.value) / 100;
    const time = period + 4 * h;
    const width = (name, length) => {
      part(name).style.width = (100 * length / time) + "%";
    };
    width("start", h);
    width("middle", period - 2 * h);
    width("end", h);
    width("first", Math.PI);
    width("last", Math.PI);
    part("value").textContent = h.toFixed(2);
    part("time").textContent = (time / period).toFixed(3);
    part("cap").textContent = (h ** 3 / 20000).toExponential(3);
    part("gap").textContent = (h ** 6 / 200000).toExponential(3);
    slider.setAttribute("aria-valuetext", "h equals " + h.toFixed(2));
  }

  slider.addEventListener("input", update);
  reset.addEventListener("click", () => {
    slider.value = "100";
    update();
  });
  update();
  slider.disabled = reset.disabled = false;
  part("demo").hidden = false;
})();
