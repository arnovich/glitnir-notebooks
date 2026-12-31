(() => {
  const figure = document.getElementById("population");
  const controls = document.getElementById("population-views");
  const plot = document.getElementById("population-plot");
  const caption = document.getElementById("population-caption");
  const individuals = plot.getAttribute("aria-label");
  const counts = caption.textContent;
  const summary = "Both groups have a mean at the threshold. One population standard deviation extends about 2.646 steps to either side. Each step is 0.0025 in signal units.";
  const spread = "The two means coincide and so do the population standard deviations. The counts disappear.";

  function show(view) {
    figure.dataset.view = view;
    plot.setAttribute("aria-label", view === "summary" ? summary : individuals);
    caption.textContent = view === "summary" ? spread : counts;
  }
  function selectedView() {
    show(controls.querySelector("input:checked").value);
  }
  controls.addEventListener("change", selectedView);
  window.addEventListener("pageshow", selectedView);
  window.addEventListener("beforeprint", () => show("points"));
  window.addEventListener("afterprint", selectedView);
  selectedView();
  controls.hidden = false;
})();
