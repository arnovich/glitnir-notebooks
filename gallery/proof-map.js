const pane = document.querySelector('#map'),
  svg = pane.querySelector('svg'),
  choose = document.querySelector('#choose'),
  vw = svg.viewBox.baseVal.width;
let scale = innerWidth < 700 ? 0.86 : 0.94;
for (const n of DATA.nodes) choose.add(new Option(n.label, n.id));
function focusNode() {
  svg.style.width = vw * scale + 'px';
  const box = svg.querySelector('.chosen rect');
  if (!box) return;
  pane.scrollLeft = (+box.getAttribute('x') + 100) * scale - pane.clientWidth / 2;
  pane.scrollTop = (+box.getAttribute('y') + 23) * scale - pane.clientHeight * 0.5;
}
function selectNode(id) {
  choose.value = id;
  for (const node of svg.querySelectorAll('g[data-id]')) {
    const selected = node.dataset.id === id;
    node.setAttribute('aria-pressed', String(selected));
    node.setAttribute('tabindex', selected ? '0' : '-1');
  }
  focusNode();
}
choose.onchange = () => show(choose.value);
document.querySelector('#plus').onclick = () => {
  scale = Math.min(2.5, scale * 1.25);
  focusNode();
};
document.querySelector('#minus').onclick = () => {
  scale = Math.max(0.15, scale / 1.25);
  focusNode();
};
document.querySelector('#fit').onclick = () => {
  scale = Math.min(pane.clientWidth / vw, pane.clientHeight / svg.viewBox.baseVal.height);
  focusNode();
};
for (const g of svg.querySelectorAll('g[data-id]')) {
  g.setAttribute('role', 'button');
  g.setAttribute('aria-label', g.querySelector('title').textContent);
  g.onkeydown = (e) => {
    const direction = { ArrowDown: 1, ArrowRight: 1, ArrowLeft: -1, ArrowUp: -1 }[e.key];
    if (direction) {
      e.preventDefault();
      const next = choose.options[choose.selectedIndex + direction];
      if (next) {
        show(next.value);
        svg.querySelector('.chosen').focus({ preventScroll: true });
      }
      return;
    }
    if (e.key === 'Enter' || e.key === ' ') {
      e.preventDefault();
      show(g.dataset.id);
    }
  };
}
let start,
  dragged = false;
pane.onpointerdown = (e) => {
  dragged = false;
  if (e.pointerType === 'mouse') start = [e.clientX, e.clientY, pane.scrollLeft, pane.scrollTop];
};
pane.onpointermove = (e) => {
  if (!start || !e.buttons || e.pointerType !== 'mouse') return;
  const x = e.clientX - start[0],
    y = e.clientY - start[1];
  if (Math.abs(x) + Math.abs(y) > 5) {
    dragged = true;
    pane.setPointerCapture(e.pointerId);
    pane.scrollLeft = start[2] - x;
    pane.scrollTop = start[3] - y;
  }
};
pane.onpointercancel = pane.onpointerup = () => (start = null);
pane.addEventListener(
  'click',
  (e) => {
    if (dragged && e.detail) e.stopPropagation();
  },
  true,
);
window.addEventListener('resize', focusNode);
show(choose.dataset.initial);
window.addEventListener('load', () => show(choose.value));
