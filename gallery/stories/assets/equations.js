// Give keyboard users access only to displays that need horizontal scrolling.
(() => {
  const equations = document.querySelectorAll(".research-note .equation");
  function update() {
    for (const equation of equations) {
      if (equation.scrollWidth > equation.clientWidth) {
        equation.setAttribute("tabindex", "0");
        equation.setAttribute("role", "group");
        equation.setAttribute("aria-label", "Equation, scroll horizontally to read");
      } else {
        equation.removeAttribute("tabindex");
        equation.removeAttribute("role");
        equation.removeAttribute("aria-label");
      }
    }
  }
  // Closed sections have no measurable width until they open.
  for (const section of document.querySelectorAll(".research-note details")) {
    section.addEventListener("toggle", update);
  }
  window.addEventListener("resize", update);
  document.fonts?.ready.then(update);
  update();
})();
