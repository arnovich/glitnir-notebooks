// Exact crossing chance and the sufficient bounds for the first argument at level b.
(() => {
  const part = name => document.getElementById("exit-" + name);
  const radius = part("radius");
  const reset = part("reset");

  // Simpson's rule for S(b), the integral of u^2 exp(u^2) from zero to b.
  function scale(b) {
    const n = 4000;
    const f = i => (i * b / n) ** 2 * Math.exp((i * b / n) ** 2);
    let sum = f(0) + f(n);
    for (let i = 1; i < n; i++) sum += (i % 2 ? 4 : 2) * f(i);
    return sum * b / n / 3;
  }

  // Two significant figures of "1 in N", with a word for large N.
  function chance(b) {
    const n = Number((scale(b) / scale(1)).toPrecision(2));
    for (const [size, word] of [[1e15, "quadrillion"], [1e12, "trillion"], [1e9, "billion"], [1e6, "million"]]) {
      if (n >= size) return "1 in " + Number((n / size).toPrecision(2)) + " " + word;
    }
    return "1 in " + n.toLocaleString("en-US");
  }

  function update() {
    const b = Number(radius.value);
    const denominator = 1 + 3 * b ** 2;
    part("value").textContent = String(b);
    part("chance").textContent = chance(b);
    part("bound").textContent = "1/" + b ** 2;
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
