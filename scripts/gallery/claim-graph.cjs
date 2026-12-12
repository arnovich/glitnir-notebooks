'use strict';

const assert = require('node:assert/strict');

const CSS = `
#claim-graph { scroll-margin-block-start: 16px; }
#claim-graph .proof-map { width: min(100%, 760px); margin-inline: auto; }
#claim-graph .proof-map a:is(:hover, :focus-visible) .proof-node rect {
  stroke: var(--blue);
  stroke-width: 3;
}
#claim-graph .claim-graph-list {
  display: none;
  padding: 0;
  margin: 0;
  list-style: none;
}
.claim-graph-list li {
  padding: 8px 12px;
  border: 1px solid var(--border);
  border-radius: 6px;
  background: var(--paper);
  overflow-wrap: anywhere;
}
.claim-graph-list li + li { margin-block-start: 6px; }
.claim-graph-list a { color: var(--blue); font-family: var(--mono); }
.claim-graph-list li > a { display: inline-flex; align-items: center; min-height: 36px; font-weight: 600; }
.claim-graph-list a:focus-visible { outline: 2px solid var(--blue); outline-offset: 3px; }
.claim-graph-uses { margin: 0; color: var(--muted); font-size: .86rem; }
.static-notebook:has(#claim-graph) .project-claim:target > .claim { outline: 2px solid var(--blue); outline-offset: 2px; }
@media (max-width: 740px) {
  #claim-graph :is(.proof-graph-layout, .claim-graph-arrow-guide) { display: none; }
  #claim-graph .claim-graph-list { display: block; }
}
`;

function linkClaimGraph(content, model) {
  const section = content.querySelector('.proof-graph-export');
  assert.ok(section, 'Missing the recorded Claim graph');
  // Glitnir 1.1 already links the diagram and supplies a mobile list.
  if (section.querySelector('.export-dependencies')) return;
  const doc = content.ownerDocument;
  const svg = section.querySelector('.proof-map');
  assert.ok(svg, 'Missing the Claim graph drawing');
  const cards = new Set([...content.querySelectorAll('[id^="cell-"]')].map(card => card.id));
  const destination = node => {
    const id = `cell-${node.name}`;
    assert.ok(cards.has(id), `Missing Claim graph destination ${node.name}`);
    return `#${id}`;
  };

  const list = doc.createElement('ul');
  list.className = 'claim-graph-list';
  for (const point of svg.querySelectorAll('.proof-node')) {
    const node = model.byId.get(`local:${point.getAttribute('data-graph-name')}`);
    assert.ok(node, 'Expected a local claim in the insertion sort graph');
    const uses = (model.dependencies.get(node.id) || []).map(id => model.byId.get(id));
    const link = doc.createElementNS(svg.namespaceURI, 'a');
    link.setAttribute('href', destination(node));
    link.setAttribute('aria-label', node.label);
    if (uses.length) link.setAttribute('aria-description', `Uses ${uses.map(node => node.label).join(', ')}`);
    point.querySelector('.proof-node-status')?.remove();
    point.replaceWith(link);
    link.append(point);

    const row = doc.createElement('li');
    const cardLink = doc.createElement('a');
    cardLink.href = destination(node);
    cardLink.textContent = node.label;
    row.append(cardLink);
    if (uses.length) {
      const dependencies = doc.createElement('p');
      dependencies.className = 'claim-graph-uses';
      dependencies.append('Uses ');
      for (const [index, dependency] of uses.entries()) {
        if (index) dependencies.append(', ');
        const anchor = doc.createElement('a');
        anchor.href = destination(dependency);
        anchor.textContent = dependency.label;
        dependencies.append(anchor);
      }
      row.append(dependencies);
    }
    list.append(row);
  }
  assert.ok(list.children.length, 'The Claim graph has no linked claims');
  section.id = 'claim-graph';
  section.setAttribute('aria-label', 'Claim graph');
  section.querySelector('h2').textContent = 'Claim graph';
  const introduction = section.querySelector('header p');
  const arrows = doc.createElement('span');
  arrows.className = 'claim-graph-arrow-guide';
  arrows.textContent = `${introduction.textContent} `;
  introduction.replaceChildren(arrows, 'Open a claim to jump to its statement.');
  svg.setAttribute('role', 'group');
  section.append(list);
  for (const edge of svg.querySelectorAll('.proof-edge')) {
    // Stay beside the intervening row when an arrow crosses more than one rank.
    const coordinates = edge.getAttribute('d').match(/-?\d+(?:\.\d+)?/g)?.map(Number);
    if (coordinates?.length !== 8) continue;
    const [fromX, fromY, , , , , centreX, toY] = coordinates;
    if (fromY - toY <= 112 || fromX === centreX) continue;
    const direction = Math.sign(fromX - centreX);
    const toX = centreX + 24 * direction;
    const bendY = toY + 40;
    edge.setAttribute('d', `M${fromX},${fromY} V${bendY + 12} Q${fromX},${bendY} ${fromX - 12 * direction},${bendY} H${toX + 12 * direction} Q${toX},${bendY} ${toX},${bendY - 12} V${toY}`);
  }
}

function finalizeClaimGraph(doc) {
  const section = doc.getElementById('claim-graph');
  assert.ok(section, 'The exported Claim graph is missing');
  section.tabIndex = -1;
  for (const link of section.querySelectorAll('a')) {
    const card = doc.getElementById(link.getAttribute('href').slice(1));
    assert.ok(card, 'The exported Claim graph has a broken theorem link');
    card.tabIndex = -1;
  }
  if (section.querySelector('.export-dependencies')) return;
  const style = doc.createElement('style');
  style.textContent = CSS;
  doc.head.append(style);
}

module.exports = {finalizeClaimGraph, linkClaimGraph};
