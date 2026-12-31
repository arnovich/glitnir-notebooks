// Presentation only. Keep the original proof cells, source and map payload byte-for-byte.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const assets = path.resolve(__dirname, '../../gallery');
const load = (file) => fs.readFileSync(path.join(assets, file), 'utf8');
const fonts = ['regular', 'medium']
  .map((face, i) => {
    const data = fs
      .readFileSync(path.join(assets, 'assets', 'inter-' + face + '.ttf'))
      .toString('base64');
    return `@font-face{font-family:Inter;src:url(data:font/ttf;base64,${data});font-weight:${i ? '500 700' : '400'}}`;
  })
  .join('\n');

function style(html, file) {
  assert.ok(
    html.includes('</head>') && !html.includes('id="reader-style"'),
    'Expected an original export',
  );
  return html.replace(
    '</head>',
    () => `<style id="reader-style">${fonts}\n${load(file)}</style></head>`,
  );
}

function reader(html) {
  const status = html.match(/<div class="export-status">([^<]+)<\/div>/);
  assert.ok(status && html.includes('<summary>Export details</summary>'), 'Missing saved status');
  const passed = status[1].match(/^(\d+) proofs? passed the last kernel check/);
  let label = 'Saved results';
  if (status[1].startsWith('Unchecked walkthrough')) label = 'Unchecked walkthrough';
  else if (html.includes('<span class="pill" data-tone="amber">Contains sorry</span>')) {
    label = 'Saved results · Includes an unfinished claim';
  } else if (passed)
    label = `Saved check · ${passed[1]} ${passed[1] === '1' ? 'proof' : 'proofs'} passed`;
  else assert.ok(status[1].startsWith('Saved results'), 'Unknown check status');
  const outline = html.match(/<nav class="export-outline"[^>]*>[\s\S]*?<\/nav>/);
  assert.ok(outline, 'Missing notebook contents');
  const jump = outline[0].replace(/ id="[^"]+"/g, '').replace('<h2>Contents</h2>', '');
  return style(html, 'reader.css')
    .replace(status[0], '')
    .replace('<summary>Export details</summary>', `<summary>${label}</summary>`)
    .replace(/<div class="export-brand">.*?<\/div>/, '')
    .replace('>Gallery</span>', '>Notebooks</span>')
    .replace('>Map</span>', '>Proof map</span>')
    .replace('>Lean source</span>', '>GitHub ↗</span>')
    .replace(
      outline[0],
      () => outline[0] + `<details class="jump"><summary>Contents</summary>${jump}</details>`,
    );
}

const maps = {
  eth: ['3-SAT and the Exponential Time Hypothesis', 'thm1'],
  '3sum-apsp': ['3SUM and shortest paths', 'thm19'],
};

function proofMap(html, name, back) {
  const [title, initial] = maps[name];
  assert.match(back, /^[\w.-]+\.html$/);
  for (const token of [
    '<main>',
    '</svg></section>',
    'const users = DATA.nodes',
    `data-id="${initial}"`,
  ]) {
    assert.ok(html.includes(token), 'Unexpected proof map structure: ' + token);
  }
  return style(html, 'proof-map.css')
    .replace(
      '<main>',
      `<nav><a href="${back}">← Walkthrough</a><a href="../../index.html#walkthroughs">Walkthroughs</a></nav>
      <header><h1>${title}</h1><p>Proof map · Unchecked walkthrough</p></header>
      <main><div class="graph"><div class="tools">
      <select id="choose" aria-label="Select a statement" data-initial="${initial}"></select>
      <div class="zoom"><button id="minus" aria-label="Zoom out">−</button>
      <button id="fit">Fit</button><button id="plus" aria-label="Zoom in">+</button></div></div>`,
    )
    .replace(
      '</svg></section>',
      '</svg></section><p>Arrows point from a statement to proofs that use it.</p></div>',
    )
    .replace('const users = DATA.nodes', 'selectNode(id);\n  const users = DATA.nodes')
    .replace('</body>', () => `<script>${load('proof-map.js')}</script></body>`);
}

function applyReader(root) {
  const entries = JSON.parse(fs.readFileSync(path.join(root, 'manifest.json'), 'utf8')).notebooks;
  for (const entry of entries) {
    const file = path.join(root, entry.html);
    const original = fs.readFileSync(file, 'utf8');
    const page = reader(original);
    // Apart from the mobile outline, saved evidence and all panes must be identical.
    const snapshot = '<p class="snapshot';
    assert.ok(original.includes(snapshot));
    const content = page.replace(/<details class="jump">[\s\S]*?<\/details>/, '');
    assert.ok(content.endsWith(original.slice(original.indexOf(snapshot))), entry.html);
    assert.ok(page.includes(entry.source_sha256));
    if (entry.walkthrough) {
      assert.ok(page.includes(entry.unchecked_notice));
      const map = path.join(root, entry.walkthrough.map);
      const raw = fs.readFileSync(map, 'utf8');
      const updated = proofMap(raw, entry.walkthrough.name, path.basename(file));
      for (const pattern of [
        /<svg [\s\S]*?<\/svg>/,
        /<script type="application\/json"[\s\S]*?<\/script>/,
      ]) {
        assert.ok(updated.includes(raw.match(pattern)[0]), map);
      }
      fs.writeFileSync(map, updated);
    }
    fs.writeFileSync(file, page);
  }
}
module.exports = { reader, proofMap, applyReader };
if (require.main === module) applyReader(process.argv[2]);
