(() => {
  const part = name => document.getElementById("switch-" + name);
  const slider = part("input");
  const push = 3, end = 12, logRange = 2;
  const x = t => 400 * t / end;
  const y = size => 90 * (1 - Math.log10(size) / logRange);
  // The closed form of one stay, for the pushed and the pushing variable.
  const stay = ([a, b], t) => [Math.exp(-t) * (a + push * t * b), Math.exp(-t) * b];
  const length = ([a, b]) => Math.hypot(a, b);

  function show() {
    const tau = Number(slider.value);
    const stretch = Math.asinh(push * tau / 2);
    // The start that an unsafe constant schedule amplifies most.
    const start = [1, Math.exp(stretch)];
    const scale = length(start);
    let state = start.map(v => v / scale), left = 0;
    const curve = [], marks = [];
    while (left < end) {
      for (let i = 0; i <= 16; i++) {
        const t = tau * i / 16;
        if (left + t > end) break;
        curve.push(x(left + t).toFixed(2) + " " + y(length(stay(state, t))).toFixed(2));
      }
      // The roles of the two variables are exchanged at a switch.
      state = stay(state, tau).reverse();
      left += tau;
      if (left <= end) marks.push("M" + x(left).toFixed(2) + " 180v-8");
    }
    part("curve").setAttribute("d", "M" + curve.join(" L"));
    part("marks").setAttribute("d", marks.join(""));
    const factor = Math.exp(stretch - tau);
    const text = factor.toFixed(3);
    part("value").textContent = tau.toFixed(2);
    part("result").textContent = "× " + text;
    const verdict = factor > 1 ? "Runs away from this start" : "Every start dies out";
    part("verdict").textContent = verdict;
    const message = "Stay " + tau.toFixed(2) + ". Each stay multiplies the distance by " + text + ". " + verdict + ".";
    slider.setAttribute("aria-valuetext", message);
    return message;
  }

  slider.addEventListener("input", show);
  for (const [button, tau] of [["short", "0.75"], ["edge", "1.63"], ["long", "2.5"]]) {
    part(button).addEventListener("click", () => {
      slider.value = tau;
      part("status").textContent = show();
    });
  }
  show();
  part("demo").hidden = false;
})();
