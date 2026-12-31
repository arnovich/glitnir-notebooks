// Sufficient bounds for the cubic on the open interval of radius b.
(() => {
  const part = name => document.getElementById("exit-" + name);
  const radius = part("radius");
  const reset = part("reset");

  function update() {
    const b = Number(radius.value);
    const denominator = 1 + 3 * b ** 2;
    part("value").textContent = String(b);
    part("safe").textContent = (b ** 2 - 1) + "/" + b ** 2;
    part("prefix").textContent = "1/" + denominator;
    part("step").textContent = "1/" + (3 * denominator);
    part("cost").textContent = String(8 * (b ** 2 + b ** 6));
    radius.setAttribute("aria-valuetext", "Threshold " + b);
  }

  radius.addEventListener("input", update);
  reset.addEventListener("click", () => {
    radius.value = "4";
    update();
  });
  update();
  radius.disabled = reset.disabled = false;
  part("calculator").hidden = false;
})();
