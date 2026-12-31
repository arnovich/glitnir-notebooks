// Display the two error intervals on a common scale from 0.30 to 1.90.
(() => {
  const radius = document.getElementById("error-radius");

  function update() {
    // Work in hundredths so the touching case at 0.30 is exact.
    const error = Math.round(radius.valueAsNumber * 100);
    document.getElementById("radius-value").value = (error / 100).toFixed(2);
    for (const [label, center] of [["step", 80], ["rest", 140]]) {
      const lower = center - error;
      const upper = center + error;
      document.getElementById(label + "-range").textContent =
        (lower / 100).toFixed(2) + " to " + (upper / 100).toFixed(2);
      const interval = document.getElementById(label + "-interval");
      interval.style.left = (lower - 30) / 1.6 + "%";
      interval.style.width = (upper - lower) / 1.6 + "%";
    }
    const result = document.getElementById("decision-result");
    if (error < 30) result.textContent = "The ranges are separate. A comparison with 1.10 works.";
    else if (error === 30) result.textContent = "The ranges touch at 1.10. Either case can give that exact reading.";
    else result.textContent = "The ranges overlap. Either case can give a reading of 1.10.";
  }

  radius.addEventListener("input", update);
  radius.disabled = false;
  update();
})();
