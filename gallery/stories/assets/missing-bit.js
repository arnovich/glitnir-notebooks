// D can end no higher than 0.4. Explore all starting gaps allowed by the band.
(() => {
  const start = document.getElementById("initial-gap");
  function update() {
    const gap = start.valueAsNumber;
    const available = 0.4 - gap;
    document.getElementById("start-value").value = gap.toFixed(2);
    document.getElementById("available-change").textContent = available.toFixed(2);
    document.getElementById("available-bar").style.width = Math.round(100 * available) + "%";
  }
  start.addEventListener("input", update);
  start.disabled = false;
  update();
})();
