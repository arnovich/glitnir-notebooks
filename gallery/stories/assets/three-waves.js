const slider = document.getElementById("waves");
const bars = document.getElementById("bars");

function showWaves() {
  const n = slider.valueAsNumber;
  document.getElementById("count").value = n;
  document.getElementById("each").textContent = (2 / Math.sqrt(n)).toFixed(3);
  document.getElementById("total").textContent = (2 * Math.sqrt(n)).toFixed(3);

  // The three-wave starting field sets the vertical scale for all sizes.
  const height = 100 * Math.sqrt(3 / n) + "%";
  bars.replaceChildren(...Array.from({ length: n }, () => {
    const bar = document.createElement("i");
    bar.style.height = height;
    return bar;
  }));
}

slider.addEventListener("input", showWaves);
slider.disabled = false;
showWaves();
