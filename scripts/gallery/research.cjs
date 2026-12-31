// Presentation for the Mathlib notebooks, in the gallery and as standalone files.
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

const RESEARCH = {
  'biochemical/PalmitateNotebook.html': {slug: 'palmitate', archive: 'Palmitate', folder: 'palmitate', wrapStatements: true, supplyBounds: true},
  'biochemical/MissingBitNotebook.html': {slug: 'missing-bit', archive: 'MissingBit', folder: 'missing-bit', equations: 4, wrapStatements: true},
  'biochemical/OneBitNotebook.html': {slug: 'one-bit', archive: 'OneBit', folder: 'one-bit', equations: 4, wrapStatements: true, pairedBounds: true},
  'biochemical/SAIFResources.html': {slug: 'saif-resources', archive: 'SAIFResources', folder: 'biochemical', equations: 5},
  'navier-stokes/ThreeWavesNotebook.html': {slug: 'three-waves', archive: 'PeriodicFlow_example'},
  'navier-stokes/OrderGapNotebook.html': {slug: 'verification-orders', archive: 'PeriodicFlow_orders'},
  'navier-stokes/TransferRatioNotebook.html': {slug: 'transfer-ratio', archive: 'PeriodicFlow_transfer'},
  'navier-stokes/OctaveStaircaseNotebook.html': {slug: 'octave-staircase', archive: 'PeriodicFlow_triad_chains'},
  'navier-stokes/CrowdedTransfersNotebook.html': {slug: 'crowded-transfers', archive: 'PeriodicFlow_cumulative_transfers'},
  'orbital-mechanics/StellarWindNotebook.html': {slug: 'stellar-wind', archive: 'StellarWind', folder: 'stellar-wind', equations: 3, wrapStatements: true},
};

function gathered(rows) {
  return '\\begin{gathered}' + rows.join('\\\\') + '\\end{gathered}';
}

// The renderer may collapse line breaks between adjacent equations.
function stackEquations(tex) {
  if (tex.includes('\\qquad')) return gathered(tex.trim().split(/\s*\\qquad\s+/));
  return tex.replace(/, &\s+/g, ',\\\\ ');
}

// Break only at the horizontal space between the two displayed inequalities.
function stackBounds(tex) {
  const pair = tex.trim().split(/\s+\\qquad\s+/);
  assert.equal(pair.length, 2, 'Expected two comparison inequalities');
  return gathered(pair);
}

// Insert line breaks only at unique terms of the five supply inequalities.
// Leave the checked source intact and fail if its layout changes.
function stackSupply(tex, index) {
  const starts = [
    ['+L'],
    ['+\\frac{415.52}', '\\ge438.52'],
    ['-50.00001', '\\ge2351.04'],
    ['\\le50.00001', '\\qquad'],
    ['+A(0)', '+20.6'],
  ];
  let rows = tex.trim();
  for (const term of starts[index]) {
    assert.equal(rows.split(term).length, 2, 'Expected one ' + term);
    rows = rows.replace(term, term === '\\qquad' ? '\\\\' : '\\\\{}' + term);
  }
  return '\\begin{gathered}' + rows + '\\end{gathered}';
}

// Glitnir 1.1 stops its preview at the first :=, including a local definition.
// In this collection only the final assignment ends a line or introduces "by".
// Also use the wrapping Lean display for long statements on phones.
function showBindings(doc, claims, {wrapStatements = false} = {}) {
  const cards = doc.querySelectorAll('.project-claim article.claim');
  assert.equal(cards.length, claims.length);
  for (const card of cards) {
    const name = card.querySelector('dfn code').textContent;
    const source = card.querySelector('.card-source pre').textContent;
    const start = source.indexOf('theorem ' + name);
    const declaration = source.slice(start);
    const end = declaration.search(/ :=(?: by)?[ \t]*$/m);
    const claim = claims.find(c => c.name.endsWith('.' + name));
    assert.ok(start >= 0 && end >= 0 && claim, name);
    const signature = declaration.slice(0, end);
    if (!wrapStatements && !signature.includes(':=')) continue;
    const heading = doc.createElement('div');
    heading.className = 'field-label';
    heading.textContent = 'Lean statement';
    const pre = doc.createElement('pre');
    pre.className = 'signature';
    pre.textContent = signature;
    card.querySelector('.claim-statement').replaceChildren(heading, pre);
    if (wrapStatements && claim.statement_expansion) {
      const expansion = doc.createElement('pre');
      expansion.className = 'signature expansion';
      expansion.textContent = claim.statement_expansion.text;
      card.querySelector('.statement-expansion .formal-expression').replaceWith(expansion);
    }
  }
}

// The detached reader can be opened from disk or under a Research Note.
// Change the two navigation targets without reserializing the proof panes.
function portableReader(page, entry, revision) {
  const {slug, archive, folder = 'research/PeriodicFlow'} = RESEARCH[entry.html];
  const note = `https://gimlelabs.com/research-notes/${slug}/`;
  const source = path.basename(entry.html, '.html') + '.lean';
  assert.match(revision, /^[a-f0-9]{40}$/);
  assert.equal(entry.source_url, `https://github.com/arnovich/glitnir-notebooks/blob/${revision}/${folder}/${source}`);
  assert.ok(page.includes(`href="${entry.source_url}"`));
  assert.ok(page.includes('source SHA-256 ' + entry.source_sha256));
  assert.ok(page.includes(`<summary>Saved check · ${entry.claims} proofs passed</summary>`));
  const result = page
    .replace('</head>', '<meta name="robots" content="noindex"></head>')
    .replace('href="../index.html" aria-label="Back to notebook gallery"', `href="${note}" aria-label="Back to research note"`)
    .replace(/>(?:Gallery|Notebooks)<\/span>/, '>Research note</span>')
    .replace(`href="${note}">Research note</a>`, `href="${note}${archive}.zip">Lean ZIP</a>`);
  assert.ok(result.includes('aria-label="Back to research note"') && result.includes('>Lean ZIP</a>'));
  return result;
}

// The biochemical gallery topic contains several independent projects.
// Refresh one edition without changing the source pin of its neighbour.
function readerPages(edition) {
  return Object.keys(RESEARCH).filter(html => (RESEARCH[html].folder || 'navier-stokes') === edition);
}

function exportReaders(root, edition = 'navier-stokes') {
  const {revision, notebooks} = JSON.parse(fs.readFileSync(path.join(root, 'manifest.json'), 'utf8'));
  const project = path.resolve(__dirname, '../..');
  const pages = readerPages(edition);
  assert.ok(pages.length, 'Unknown edition ' + edition);
  for (const html of pages) {
    const folder = RESEARCH[html].folder || 'research/PeriodicFlow';
    const output = path.join(project, folder.split('/')[0], 'html');
    fs.mkdirSync(output, {recursive: true});
    const entry = notebooks.find(book => book.html === html);
    assert.ok(entry, 'Missing export for ' + html);
    const source = path.join(project, folder, path.basename(html, '.html') + '.lean');
    assert.equal(createHash('sha256').update(fs.readFileSync(source)).digest('hex'), entry.source_sha256);
    const page = fs.readFileSync(path.join(root, html), 'utf8');
    fs.writeFileSync(path.join(output, path.basename(html)), portableReader(page, entry, revision));
  }
}

module.exports = {RESEARCH, showBindings, stackBounds, stackEquations, stackSupply, portableReader, readerPages};
if (require.main === module) exportReaders(process.argv[2], process.argv[3]);
