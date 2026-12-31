// Necessary net use by a cut-off in the final 28 seconds for a 90% target.
(() => {
  const elapsed = document.getElementById("elapsed");
  const point = document.getElementById("cutoff-point");

  function update() {
    const t = elapsed.valueAsNumber;
    // Keep five decimal places as integers until the final display.
    const use = 59193599 - 2060000 * (600 - t);
    document.getElementById("cutoff-time").value = t + " s";
    document.getElementById("cutoff-second").textContent = String(t);
    document.getElementById("net-use").textContent = (use / 100000).toFixed(5);
    document.getElementById("donor-required").textContent = ((use - 500000) / 100000).toFixed(5);
    point.style.left = (t - 572) / 28 * 100 + "%";
    point.style.bottom = use / 600000 + "%";
  }

  elapsed.addEventListener("input", update);
  elapsed.disabled = false;
  update();
})();
