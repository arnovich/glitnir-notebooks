'use strict';

const assert = require('node:assert/strict');

const CSS = `
.export-derivation { margin-block: 16px 24px; border: 1px solid var(--border); border-radius: 8px; background: var(--paper); }
.export-derivation summary { cursor: pointer; }
.export-derivation summary:focus-visible { outline: 2px solid var(--blue); outline-offset: -2px; }
.export-derivation > summary { padding: 12px 16px; color: var(--blue); font-weight: 650; }
.derivation-body { padding: 0 16px 16px; }
.derivation-note { margin-block: 0 12px; color: var(--muted); font-size: .9rem; }
.derivation-list { margin: 0; padding: 0; list-style: none; }
.derivation-list > li + li { margin-block-start: 6px; }
.derivation-branch, .derivation-step { border: 1px solid var(--border); border-radius: 6px; }
.derivation-branch > summary, .derivation-step > summary { padding: 7px 10px; overflow-wrap: anywhere; }
.derivation-branch > summary { background: var(--blue-soft); font-weight: 650; }
.derivation-branch > .derivation-list { margin: 8px 8px 8px 12px; }
.derivation-step > summary code { background: transparent; padding: 0; }
.derivation-line { margin-inline-start: .45em; color: var(--muted); font: inherit; font-size: .8em; }
.derivation-goals { padding: 3px 10px 10px; }
.derivation-goals h4 { margin: 9px 0 4px; font-size: .85rem; }
.derivation-goals pre { margin: 0 0 5px; padding: 8px; white-space: pre-wrap; overflow-wrap: anywhere; background: var(--code-bg, var(--blue-soft)); border-radius: 4px; font-size: .8rem; }
.derivation-goals p { margin: 0; font-size: .85rem; color: var(--muted); }
@media (max-width: 600px) {
  .derivation-body { padding-inline: 10px; }
  .derivation-branch > .derivation-list { margin-inline: 6px; }
  .derivation-branch > summary, .derivation-step > summary { min-height: 44px; align-content: center; }
}
`;

const BRANCHES = {
  nil: 'Empty list',
  cons: 'Nonempty list',
  pos: 'Insert before the head (x ≤ y)',
  'pos.left': 'Show that x is a lower bound',
  'pos.left.inl': 'The member is the old head',
  'pos.left.inr': 'The member is in the tail',
  'pos.right': 'The original list is ordered',
  neg: 'Insert into the tail (¬ (x ≤ y))',
  'neg.left': 'Keep the old head as a lower bound',
  'neg.right': 'The new tail stays ordered',
};

function addDerivation(doc, derivation) {
  const claim = doc.getElementById(`cell-${derivation.claim}`);
  assert.ok(claim, `Missing derivation claim ${derivation.claim}`);

  const element = (tag, className, text) => {
    const node = doc.createElement(tag);
    if (className) node.className = className;
    if (text) node.textContent = text;
    return node;
  };
  const goals = (container, title, values) => {
    container.append(element('h4', '', title));
    for (const goal of values) container.append(element('pre', '', goal));
    if (!values.length) {
      container.append(element('p', '', title === 'Goals after'
        ? 'No goals remain in this step’s scope.' : 'No goals recorded.'));
    }
  };

  const children = new Map();
  for (const step of derivation.steps) {
    if (!children.has(step.parent)) children.set(step.parent, []);
    children.get(step.parent).push(step);
  }
  const renderList = parent => {
    const list = element('ul', 'derivation-list');
    for (const step of children.get(parent) ?? []) {
      const row = element('li');
      const detail = element('details', step.branch ? 'derivation-branch' : 'derivation-step');
      const summary = element('summary');
      detail.append(summary);
      if (step.branch) {
        const name = /^case (\S+)/.exec(step.before[0] ?? '')?.[1];
        summary.textContent = Object.hasOwn(BRANCHES, name) ? BRANCHES[name] : name ? `Case ${name}` : 'Branch';
      } else {
        const code = element('code', '', step.text.split('\n')[0]);
        const line = element('span', 'derivation-line', `L${step.line}`);
        summary.append(code, line);
        const body = element('div', 'derivation-goals');
        const source = element('a', '', `View Lean line ${step.line}`);
        assert.ok(doc.getElementById(`source-L${step.line}`), 'Missing derivation source line');
        source.href = `#source-L${step.line}`;
        body.append(source);
        goals(body, 'Goals before', step.before);
        goals(body, 'Goals after', step.after);
        detail.append(body);
      }
      if (children.has(step.id)) detail.append(renderList(step.id));
      row.append(detail);
      list.append(row);
    }
    return list;
  };
  const detail = element('details', 'export-derivation');
  detail.id = 'insertion-sort-derivation';
  const body = element('div', 'derivation-body');
  body.append(element('p', 'derivation-note',
    'Recorded goals from this saved Lean source. Open a branch or tactic to follow the proof.'), renderList(null));
  detail.append(element('summary', '', 'Derivation'), body);
  const tabs = doc.querySelector('.export-tabs');
  if (tabs?.querySelector('a[href="#claim-graph"]')) {
    const tab = element('a', 'derivation-tab', 'Derivation');
    tab.id = 'derivation-tab';
    tab.href = '#' + detail.id;
    tabs.querySelector('a[href="#source-view"]').before(tab);
    const pane = element('section', 'export-pane alternate-pane');
    pane.id = 'derivation';
    pane.setAttribute('aria-labelledby', tab.id);
    pane.append(detail);
    doc.querySelector('.document-pane').before(pane);
    const link = element('a', 'inspect', 'View derivation →');
    link.href = '#' + detail.id;
    claim.append(link);
    detail.open = true;
    const name = derivation.claim.split('.').at(-1);
    detail.querySelector('summary').textContent = 'Derivation · ' + name;
    const back = element('a', 'inspect', 'Read ' + name + ' in Notebook');
    back.href = '#' + claim.id;
    body.prepend(back);
  } else {
    claim.append(detail);
  }
  doc.head.append(element('style', '', CSS));
}

module.exports = {addDerivation};
