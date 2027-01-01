// Presentation for the Mathlib notebooks, in the gallery and as standalone files.
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

const FLOW = 'research/navier-stokes';
const RESEARCH = {
  'biochemical/PalmitateNotebook.html': {slug: 'palmitate', folder: 'research/biochemical-systems/palmitate', wrapStatements: true, supplyBounds: true},
  'biochemical/MissingBitNotebook.html': {slug: 'missing-bit', folder: 'research/biochemical-systems/missing-bit', equations: 4, wrapStatements: true},
  'biochemical/OneBitNotebook.html': {slug: 'one-bit', folder: 'research/biochemical-systems/one-bit', equations: 4, wrapStatements: true, pairedBounds: true},
  'biochemical/SAIFBindingNotebook.html': {slug: 'saif-binding', folder: 'research/biochemical-systems/saif-binding', equations: 5, wrapStatements: true, equilibriumPair: true},
  'biochemical/PopulationNotebook.html': {slug: 'saif-population', folder: 'research/biochemical-systems/saif-population', displayRows: [0, 5, 0], wrapStatements: true},
  'biochemical/LipidTurnoverNotebook.html': {slug: 'lipid-turnover', folder: 'research/biochemical-systems/lipid-turnover', displayRows: [2, 0, 0, 3, 0], wrapStatements: true},
  'biochemical/OvershootNotebook.html': {slug: 'the-overshoot', folder: 'research/biochemical-systems/the-overshoot', displayRows: [3, 2, 2, 0, 0], wrapStatements: true},
  'biochemical/SAIFResources.html': {slug: 'saif-resources', folder: 'research/biochemical-systems/saif-resources', equations: 5},
  'navier-stokes/ThreeWavesNotebook.html': {slug: 'three-waves'},
  'navier-stokes/OrderGapNotebook.html': {slug: 'verification-orders'},
  'navier-stokes/TransferRatioNotebook.html': {slug: 'transfer-ratio'},
  'navier-stokes/OctaveStaircaseNotebook.html': {slug: 'octave-staircase'},
  'navier-stokes/CrowdedTransfersNotebook.html': {slug: 'crowded-transfers'},
  'control-theory/UnequalNotebook.html': {slug: 'a-stronger-link', folder: 'research/control-theory/a-stronger-link', equations: 4, wrapStatements: true},
  'control-theory/SilentMoveNotebook.html': {slug: 'the-next-mode', folder: 'research/control-theory/the-next-mode', equations: 3, wrapStatements: true, inlineProofs: true},
  'control-theory/SwitchNotebook.html': {slug: 'when-to-switch', folder: 'research/control-theory/when-to-switch', displayRows: [2, 2, 0, 0], wrapStatements: true},
  'control-theory/GridNotebook.html': {slug: 'the-heavier-line', folder: 'research/control-theory/the-heavier-line', displayRows: [2, 0], wrapStatements: true},
  'ocean-circulation/SaltNotebook.html': {slug: 'same-freshwater', folder: 'research/ocean-circulation/same-freshwater', displayRows: [0, 2, 2, 0, 0], shortArrows: true, wrapStatements: true},
  'stochastic-systems/FirstExitNotebook.html': {slug: 'stopping-the-cubic', folder: 'research/stochastic-systems/stopping-the-cubic', displayRows: [0, 2, 2, 0, 2, 0, 0, 0, 0], wrapStatements: true},
  'orbital-mechanics/FullOrbitNotebook.html': {slug: 'full-orbit', folder: 'research/orbital-mechanics/full-orbit', displayRows: [3, 2, 3], wrapStatements: true},
  'orbital-mechanics/StellarWindNotebook.html': {slug: 'stellar-wind', folder: 'research/orbital-mechanics/stellar-wind', equations: 3, wrapStatements: true},
};

function gathered(rows) {
  return '\\begin{gathered}' + rows.join('\\\\') + '\\end{gathered}';
}

// The renderer may collapse line breaks between adjacent equations.
function stackEquations(tex, {shortArrows = false} = {}) {
  // Use the short arrow so each salinity trajectory fits on one phone line.
  if (shortArrows) tex = tex.replaceAll('\\longrightarrow ', '\\to ');
  if (tex.includes('\\qquad')) return gathered(tex.trim().split(/\s*\\qquad\s+/));
  return tex.replace(/, &\s+/g, ',\\\\ ');
}

// Keep the signed terms of the long comparison estimates on separate lines.
function stackTransfer(tex, index) {
  if (index === 2) return tex.replace('4R/(1+R)^2', '\\frac{4R}{(1+R)^2}');
  const breaks = {1: ['- (79/', '+ (1+q'], 5: ['-(P+S)'], 6: ['\\le']};
  if (!breaks[index]) return tex;
  for (const term of breaks[index]) {
    assert.ok(tex.includes(term), term);
    tex = tex.replace(term, '\\\\{}' + term);
  }
  return gathered([tex]);
}

// Break only at the horizontal space between the two displayed relations.
function stackBounds(tex) {
  const pair = tex.trim().split(/\s*\\qquad\s+/);
  assert.equal(pair.length, 2, 'Expected two displayed relations');
  return gathered(pair);
}

// Align the loss term with the right-hand side of the controller equation.
function stackDifference(tex) {
  const parts = tex.trim().split('-0.03');
  assert.equal(parts.length, 2, 'Expected one controller loss term');
  return '\\begin{aligned}' + parts[0].replace('=', '&=') + '\\\\&{}-0.03' + parts[1] + '\\end{aligned}';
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
// The reviewed proof assignments normally end a line or introduce "by".
// The vibration reader also has inline proof terms with no assignments of their own.
// Also use the wrapping Lean display for long statements on phones.
function showBindings(doc, claims, {wrapStatements = false, inlineProofs = false} = {}) {
  const cards = doc.querySelectorAll('.project-claim article.claim');
  assert.equal(cards.length, claims.length);
  for (const card of cards) {
    const name = card.querySelector('dfn code').textContent;
    const source = card.querySelector('.card-source pre').textContent;
    const start = source.indexOf('theorem ' + name);
    const declaration = source.slice(start);
    let end = declaration.search(/ :=(?: by)?[ \t]*$/m);
    if (end < 0 && inlineProofs) end = declaration.lastIndexOf(' :=');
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
  const {slug, folder} = RESEARCH[entry.html];
  const sourceFolder = folder || FLOW + '/PeriodicFlow';
  const note = `https://notebooks.gimlelabs.com/discoveries/${slug}/`;
  const repository = 'https://github.com/gimlelabs/glitnir-notebooks';
  const project = `${repository}/tree/main/${folder || FLOW}`;
  const source = path.basename(entry.html, '.html') + '.lean';
  assert.match(revision, /^[a-f0-9]{40}$/);
  assert.equal(entry.source_url, `${repository}/blob/${revision}/${sourceFolder}/${source}`);
  assert.ok(page.includes(`href="${entry.source_url}"`));
  assert.ok(page.includes('source SHA-256 ' + entry.source_sha256));
  assert.ok(page.includes(`<summary>Saved check · ${entry.claims} proofs passed</summary>`));
  const result = page
    .replace('</head>', '<meta name="robots" content="noindex"></head>')
    .replace(`href="../discoveries/${slug}/index.html"`, `href="${note}"`)
    .replaceAll('href="../index.html"', 'href="https://notebooks.gimlelabs.com/"')
    .replace(/<a class="gallery-source" href=/, `<a class="gallery-source" href="${project}">Lean project</a><a class="gallery-source" href=`)
    .replace(/>(?:GitHub ↗|Lean source)<\/span>/, '>Lean file ↗</span>');
  assert.ok(result.includes(`href="${note}"`) && result.includes(`href="${project}">Lean project</a>`));
  return result;
}

// The biochemical gallery topic contains several independent projects.
// Refresh one edition without changing the source pin of its neighbour.
function readerPages(edition) {
  const name = edition === 'biochemical' ? 'saif-resources' : edition;
  return Object.keys(RESEARCH).filter(html => path.basename(RESEARCH[html].folder || FLOW) === name);
}

function exportReaders(root, edition = 'navier-stokes') {
  const {revision, notebooks} = JSON.parse(fs.readFileSync(path.join(root, 'manifest.json'), 'utf8'));
  const project = path.resolve(__dirname, '../..');
  const pages = readerPages(edition);
  assert.ok(pages.length, 'Unknown edition ' + edition);
  for (const html of pages) {
    const {folder} = RESEARCH[html];
    const output = path.join(project, folder || FLOW, 'html');
    fs.mkdirSync(output, {recursive: true});
    const entry = notebooks.find(book => book.html === html);
    assert.ok(entry, 'Missing export for ' + html);
    const source = path.join(project, folder || FLOW + '/PeriodicFlow', path.basename(html, '.html') + '.lean');
    assert.equal(createHash('sha256').update(fs.readFileSync(source)).digest('hex'), entry.source_sha256);
    const page = fs.readFileSync(path.join(root, html), 'utf8');
    fs.writeFileSync(path.join(output, path.basename(html)), portableReader(page, entry, revision));
  }
}

module.exports = {RESEARCH, showBindings, stackBounds, stackDifference, stackEquations, stackSupply, stackTransfer, portableReader, readerPages};
if (require.main === module) exportReaders(process.argv[2], process.argv[3]);
