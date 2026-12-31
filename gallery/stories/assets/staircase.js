// The graph rescales the axes so that each path fits the same octave.
(() => {
  const selector = document.getElementById("links");
  const percent = new Intl.NumberFormat("en", { maximumFractionDigits: 2 });
  function update() {
    const length = selector.valueAsNumber;
    const n = length / 2;
    const start = "(" + n + ", " + n + ")";
    const end = "(" + length + ", " + length + ")";
    const step = 158 / n;
    document.getElementById("step-count").value = length;
    document.getElementById("step-percent").textContent =
      percent.format(Math.floor(10000 * (length * length - 1) / (length * length)) / 100) + "%";
    document.getElementById("step-start").textContent = start;
    document.getElementById("step-end").textContent = end;
    document.getElementById("step-path").setAttribute("d", "M37 182" + ("h" + step + "v-" + step).repeat(n));
    document.getElementById("path-label").textContent = "Alternating unit steps from " + start + " to " + end;
  }
  selector.addEventListener("input", update);
  selector.disabled = false;
  update();
})();
