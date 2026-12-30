// Presentation for the Mathlib notebooks, in the gallery and as standalone files.
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

const RESEARCH = {
  'navier-stokes/ThreeWavesNotebook.html': {slug: 'three-waves', archive: 'example'},
  'navier-stokes/OrderGapNotebook.html': {slug: 'verification-orders', archive: 'orders'},
  'navier-stokes/TransferRatioNotebook.html': {slug: 'transfer-ratio', archive: 'transfer'},
  'navier-stokes/OctaveStaircaseNotebook.html': {slug: 'octave-staircase', archive: 'triad_chains'},
  'navier-stokes/CrowdedTransfersNotebook.html': {slug: 'crowded-transfers', archive: 'cumulative_transfers'},
};

// Glitnir 1.1 stops its preview at the first :=, including a local definition.
// In this collection only the final assignment ends a line or introduces "by".
// Use the exact Lean statement in those cards. Keep the saved source intact.
function showBindings(doc, claims) {
  const cards = doc.querySelectorAll('.project-claim article.claim');
  assert.equal(cards.length, claims.length);
  for (const card of cards) {
    const name = card.querySelector('dfn code').textContent;
    const source = card.querySelector('.card-source pre').textContent;
    const start = source.indexOf('theorem ' + name);
    const declaration = source.slice(start);
    const end = declaration.search(/ :=(?: by)?[ \t]*$/m);
    assert.ok(start >= 0 && end >= 0 && claims.some(c => c.name.endsWith('.' + name)), name);
    const signature = declaration.slice(0, end);
    if (!signature.includes(':=')) continue;
    const heading = doc.createElement('div');
    heading.className = 'field-label';
    heading.textContent = 'Lean statement';
    const pre = doc.createElement('pre');
    pre.className = 'signature';
    pre.textContent = signature;
    card.querySelector('.claim-statement').replaceChildren(heading, pre);
  }
}

// The detached reader can be opened from disk or under a Research Note.
// Change the two navigation targets without reserializing the proof panes.
function portableReader(page, entry, revision) {
  const {slug, archive} = RESEARCH[entry.html];
  const note = `https://gimlelabs.com/research-notes/${slug}/`;
  const source = path.basename(entry.html, '.html') + '.lean';
  assert.match(revision, /^[a-f0-9]{40}$/);
  assert.equal(entry.source_url, `https://github.com/arnovich/glitnir-notebooks/blob/${revision}/research/PeriodicFlow/${source}`);
  assert.ok(page.includes(`href="${entry.source_url}"`));
  assert.ok(page.includes('source SHA-256 ' + entry.source_sha256));
  assert.ok(page.includes(`<summary>Saved check · ${entry.claims} proofs passed</summary>`));
  const result = page
    .replace('</head>', '<meta name="robots" content="noindex"></head>')
    .replace('href="../index.html" aria-label="Back to notebook gallery"', `href="${note}" aria-label="Back to research note"`)
    .replace('>Notebooks</span>', '>Research note</span>')
    .replace(`href="${note}">Research note</a>`, `href="${note}PeriodicFlow_${archive}.zip">Lean ZIP</a>`);
  assert.ok(result.includes('aria-label="Back to research note"') && result.includes('>Lean ZIP</a>'));
  return result;
}

function exportReaders(root) {
  const {revision, notebooks} = JSON.parse(fs.readFileSync(path.join(root, 'manifest.json'), 'utf8'));
  const project = path.resolve(__dirname, '../../research');
  const output = path.join(project, 'html');
  fs.mkdirSync(output, {recursive: true});
  for (const html of Object.keys(RESEARCH)) {
    const entry = notebooks.find(book => book.html === html);
    assert.ok(entry, 'Missing export for ' + html);
    const source = path.join(project, 'PeriodicFlow', path.basename(html, '.html') + '.lean');
    assert.equal(createHash('sha256').update(fs.readFileSync(source)).digest('hex'), entry.source_sha256);
    const page = fs.readFileSync(path.join(root, html), 'utf8');
    fs.writeFileSync(path.join(output, path.basename(html)), portableReader(page, entry, revision));
  }
}

module.exports = {RESEARCH, showBindings, portableReader};
if (require.main === module) exportReaders(process.argv[2]);
