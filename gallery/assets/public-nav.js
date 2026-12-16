const productsMenu = document.querySelector("#public-nav details");
document.addEventListener("click", (event) => {
  if (!productsMenu.contains(event.target) || event.target.closest("a")) {
    productsMenu.open = false;
  }
});
document.addEventListener("keydown", (event) => {
  if (event.key === "Escape" && productsMenu.open) {
    productsMenu.open = false;
    productsMenu.querySelector("summary").focus();
  }
});
document.addEventListener("focusin", (event) => {
  if (!productsMenu.contains(event.target)) productsMenu.open = false;
});
