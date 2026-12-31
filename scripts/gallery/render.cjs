// Drive the pinned Glitnir renderer and its Export HTML over prepared snapshots.
// The renderer only reads: every request it makes is answered from the inputs.
const assert = require('node:assert/strict');
const fs = require('node:fs/promises');
const {readFileSync} = require('node:fs');
const path = require('node:path');
const {JSDOM} = require('jsdom');

const ROOT = path.resolve(__dirname, '../..');
const NOTEBOOK_NAVIGATION_CSS = readFileSync(path.join(ROOT, 'gallery/notebook-navigation.css'), 'utf8');
// Glitnir's own words for saved results that were not compared with any environment.
const {finalizeClaimGraph, linkClaimGraph} = require('./claim-graph.cjs');
const {addDerivation} = require('./derivation.cjs');

const RECORDED = 'Saved results, shown as recorded';
const escape = value => String(value).replace(/[&<>"']/g, char => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'}[char]));
const TOPICS = {basics: 'Short proofs', circuits: 'Linear systems', biochemical: 'Biochemical systems', 'navier-stokes': 'Navier–Stokes', 'orbital-mechanics': 'Orbital mechanics', 'control-theory': 'Control theory', 'ocean-circulation': 'Ocean circulation', 'stochastic-systems': 'Stochastic systems'};
const {RESEARCH, showBindings, stackBounds, stackDifference, stackEquations, stackSupply, stackTransfer} = require('./research.cjs');
const TITLES = {
  'basics/Parity.html': 'Why one flipped bit changes parity',
  'basics/Starter.html': 'Reusing a fact',
  'basics/InsertionSort.html': 'Why insertion sort works',
  'basics/ScalarDecay.html': 'Staying within bounds',
  'circuits/LinearCircuitFibonacci.html': 'Two ways to get Fibonacci',
  'circuits/LinearCircuitJordan.html': 'Comparing Jordan chains',
  'biochemical/PalmitateNotebook.html': 'How much supply does a fixed palmitoyl-CoA concentration hide?',
  'biochemical/MissingBitNotebook.html': 'Can one missing bit defeat every production schedule?',
  'biochemical/OneBitNotebook.html': 'How late can one noisy reading still help?',
  'biochemical/SAIFBindingNotebook.html': 'How much binding can a feedback loop tolerate?',
  'biochemical/PopulationNotebook.html': 'One in eight or seven in eight?',
  'biochemical/LipidTurnoverNotebook.html': 'Do different lipid trajectories mean different turnover?',
  'biochemical/SAIFResources.html': 'Can a feedback loop stay within budget?',
  'navier-stokes/ThreeWavesNotebook.html': 'Large flows that stay smooth',
  'navier-stokes/OrderGapNotebook.html': 'How many corrections does a proof need?',
  'navier-stokes/TransferRatioNotebook.html': 'A necessary condition for blowup',
  'navier-stokes/OctaveStaircaseNotebook.html': 'A staircase through Fourier space',
  'navier-stokes/CrowdedTransfersNotebook.html': 'How many outputs can one Fourier mode feed?',
  'control-theory/UnequalNotebook.html': 'When can a stronger middle link make transfer worse?',
  'control-theory/SilentMoveNotebook.html': 'The next mode rings',
  'ocean-circulation/SaltNotebook.html': 'The same freshwater, in a different order',
  'stochastic-systems/FirstExitNotebook.html': 'How likely is a noisy system to reach four?',
  'orbital-mechanics/FullOrbitNotebook.html': 'One orbit is the exact limit for two bursts',
  'orbital-mechanics/StellarWindNotebook.html': 'Can reversing two bursts let a planet escape?',
  'walkthroughs/3sum-apsp/ThreeSumApspWalkthrough.html': '3SUM and shortest paths',
  'walkthroughs/eth/EthWalkthrough.html': 'A proposed 3-SAT algorithm',
};
const DESCRIPTIONS = {
  'basics/Parity.html': 'A parity check catches one flipped bit but can miss two.',
  'basics/Starter.html': 'See how one fact helps prove two different cases.',
  'basics/InsertionSort.html': 'Prove that sorting keeps every element, including duplicates.',
  'basics/ScalarDecay.html': 'Follow a decaying quantity and spot the claim left unproved.',
  'circuits/LinearCircuitFibonacci.html': 'Why do two different systems produce the same sequence forever?',
  'circuits/LinearCircuitJordan.html': 'See how two damped systems can give identical observations.',
  'biochemical/PalmitateNotebook.html': 'Compare a finite reserve with a fixed concentration. How much donor must arrive, and how soon, to make 90% as much phospholipid?',
  'biochemical/MissingBitNotebook.html': 'Compare two possible demands on a metabolite. Why does one fixed schedule fail where feedback succeeds?',
  'biochemical/OneBitNotebook.html': 'Choose an enzyme production schedule with one yes-or-no answer. How much measurement error can it tolerate?',
  'biochemical/SAIFBindingNotebook.html': 'Compare the binding limits at equilibrium and during the response. Can the total rise while free output falls below its target range?',
  'biochemical/PopulationNotebook.html': 'See how identical reporter means and variances can hide different fractions of free outputs in range.',
  'biochemical/LipidTurnoverNotebook.html': 'Test whether the timing of a shared, changing source can explain two different lipid profiles with equal retention.',
  'biochemical/SAIFResources.html': 'Bound both inputs over 100 time units, no matter when new binding sites become available.',
  'navier-stokes/ThreeWavesNotebook.html': 'Build large flows from widely separated waves and prove smoothness under a fixed disturbance bound.',
  'navier-stokes/OrderGapNotebook.html': 'Compare two tests for smoothness and see why one needs exponentially more terms.',
  'navier-stokes/TransferRatioNotebook.html': 'See why the transfer ratio for exact Galerkin solutions cannot tend to one half as the Fourier cutoff grows.',
  'navier-stokes/OctaveStaircaseNotebook.html': 'Double the frequency in 100 steps while every selected exchange reaches at least 99.99% of its bound.',
  'navier-stokes/CrowdedTransfersNotebook.html': 'Count the active outputs of each wave and see which transfers must survive deletion near a first singularity.',
  'control-theory/UnequalNotebook.html': 'A tenfold increase in coupling costs more than a ninth of the best transfer, even after both pulses are redesigned.',
  'control-theory/SilentMoveNotebook.html': 'The fastest move that quiets the first two harmonics makes the third ring as loudly as possible. For a distance of π at speed at most one, 5% more time can silence all three.',
  'ocean-circulation/SaltNotebook.html': 'Two pulses deliver the same total freshwater and spend the same time at each level. In a simple ocean model, one reverses the current and the other lets it recover.',
  'stochastic-systems/FirstExitNotebook.html': 'An Euler simulation jumps from one to five and falls to zero. Keeping the first crossing helps bound the risk over all future time.',
  'orbital-mechanics/FullOrbitNotebook.html': 'Two bursts always match the final orbit through one initial period. At every later deadline a three-burst wind can defeat every pair.',
  'orbital-mechanics/StellarWindNotebook.html': 'Two bursts eject 15% and 45% of a star’s initial mass. Their order decides whether its planet escapes.',
};
const WALKTHROUGHS = {
  eth: 'Explore the argument and its implications for the Exponential Time Hypothesis.',
  '3sum-apsp': 'Trace the connection between finding triples and computing shortest paths.',
};

function rewriteReferences(content, notebooks) {
  for (const link of content.querySelectorAll('a[href]')) {
    const url = new URL(link.getAttribute('href'), 'https://export.invalid');
    if (url.origin !== 'https://export.invalid' || url.pathname !== '/') continue;
    const module = url.searchParams.get('reference') || url.searchParams.get('notebook');
    const target = notebooks.find(item => item.snapshot.file === `${module}.lean`);
    if (target) link.href = `https://gallery.invalid/${target.html}`;
  }
}

// Glitnir's renderer shows a Markdown link to another site as its source text.
// On pages with external references, turn such text outside code and mathematics into links.
const MARKDOWN_LINK = /\[([^\]\n]+)\]\(\s*(https:\/\/[^)\s]+)\)/g;
function linkMarkdown(doc, root) {
  const walker = doc.createTreeWalker(root, doc.defaultView.NodeFilter.SHOW_TEXT);
  const nodes = [];
  while (walker.nextNode()) {
    if (!walker.currentNode.parentElement.closest('a,code,pre,.math')) nodes.push(walker.currentNode);
  }
  for (const node of nodes) {
    const text = node.nodeValue;
    const matches = [...text.matchAll(MARKDOWN_LINK)];
    if (!matches.length) continue;
    const fragment = doc.createDocumentFragment();
    let at = 0;
    for (const match of matches) {
      fragment.append(text.slice(at, match.index));
      const link = doc.createElement('a');
      link.href = match[2];
      link.rel = 'noopener noreferrer';
      match[1].split('`').forEach((part, index) => {
        if (!part) return;
        if (index % 2) { const code = doc.createElement('code'); code.textContent = part; link.append(code); } else link.append(part);
      });
      fragment.append(link);
      at = match.index + match[0].length;
    }
    fragment.append(text.slice(at));
    node.replaceWith(fragment);
  }
}

const drawn = view => Boolean(view.querySelector('svg.circuit-scene, .view-body img'));
const unavailableNote = view => Boolean(view.querySelector('.note-line[data-tone="red"]'));

function validateExport(html, entry) {
  const dom = new JSDOM(html);
  try {
    const doc = dom.window.document;
    assert.equal(doc.querySelectorAll('script,iframe,object,embed,form,.view-wait,.katex-error').length, 0, 'Unsafe or incomplete export');
    assert.ok(doc.body.textContent.includes(entry.snapshot.sha256), 'Missing source fingerprint');
    if (entry.walkthrough) {
      // A walkthrough has no results: its notice says it is unchecked, never recorded.
      assert.ok(doc.body.textContent.includes(entry.snapshot.preview.notice), 'Walkthrough must be shown as unchecked');
      assert.ok(!doc.body.textContent.includes(RECORDED), 'A walkthrough has no saved results');
    } else assert.ok(doc.body.textContent.includes(RECORDED), 'Saved results must be shown as recorded');
    for (const claim of entry.snapshot.project_claims) {
      assert.ok(doc.getElementById(`cell-${claim.name}`), `Missing claim ${claim.name}`);
    }
    const views = [...doc.querySelectorAll('.view-cell')];
    assert.equal(views.length, entry.snapshot.views.length, 'Missing diagram');
    const failed = (entry.diagram_errors || []).length;
    assert.equal(views.filter(drawn).length, views.length - failed, 'Diagram has no drawing');
    assert.equal(views.filter(view => !drawn(view) && unavailableNote(view)).length, failed, 'Unavailable diagram has no note');
    for (const element of doc.querySelectorAll('*')) {
      for (const attribute of element.attributes) assert.ok(!/^on/i.test(attribute.name), 'Event handler in export');
    }
    for (const image of doc.images) assert.ok(image.src.startsWith('data:image/'), 'Image is not embedded');
  } finally { dom.window.close(); }
}

function addNotebookNavigation(doc, entry) {
  // Keep galleries light even when built with a release predating light exports.
  doc.documentElement.dataset.theme = 'light';
  doc.documentElement.style.colorScheme = 'light';
  const app = doc.querySelector('.app');
  assert.ok(app, 'Missing notebook container');
  const nav = doc.createElement('nav');
  nav.className = 'gallery-nav';
  nav.setAttribute('aria-label', 'Notebook navigation');
  // Pages sit one folder deep (topic/), walkthroughs two (walkthroughs/name/).
  const index = '../'.repeat(Math.max(1, (entry.html || '').split('/').length - 1)) + 'index.html';
  const source = `<a class="gallery-source" href="${escape(entry.source_url)}" title="View ${escape(entry.snapshot.file)} on GitHub"><svg viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true" focusable="false"><path d="m7 5-5 5 5 5m6-10 5 5-5 5"/></svg><span>Lean source</span></a>`;
  const map = entry.walkthrough ? `<a class="gallery-source gallery-map" href="${escape(path.posix.basename(entry.walkthrough.map))}" title="The clickable map of the proof"><svg viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true" focusable="false"><circle cx="10" cy="4" r="2"/><circle cx="4" cy="16" r="2"/><circle cx="16" cy="16" r="2"/><path d="m9 6-4 8m6-8 4 8"/></svg><span>Map</span></a>` : '';
  const slug = RESEARCH[entry.html]?.slug;
  const note = slug ? `<a class="gallery-source" href="https://gimlelabs.com/research-notes/${slug}/">Research note</a>` : '';
  const nativeTabs = doc.querySelector('.export-tabs a[href="#claim-graph"]');
  const claimGraph = entry.claim_graph && !nativeTabs ? '<a class="gallery-source" href="#claim-graph">Claim graph</a>' : '';
  const derivation = entry.derivation && !nativeTabs ? '<a class="gallery-source" href="#insertion-sort-derivation">Derivation</a>' : '';
  nav.innerHTML = `<a class="gallery-back" href="${index}" aria-label="Back to notebook gallery"><svg viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true" focusable="false"><path d="m11 5-5 5 5 5M6 10h10"/></svg><span>Gallery</span></a>${note || map || claimGraph || derivation ? `<span class="gallery-actions">${note}${map}${claimGraph}${derivation}${source}</span>` : source}`;
  app.prepend(nav);
  const style = doc.createElement('style');
  style.textContent = NOTEBOOK_NAVIGATION_CSS;
  doc.head.append(style);
}

// The renderer's scripts, as its page lists them and in that order. The page is the
// one list: Glitnir may split or rename its scripts between releases.
function rendererScripts(media) {
  const html = readFileSync(path.join(media, 'index.html'), 'utf8');
  return [...html.matchAll(/<script src="\/([^"]+)"><\/script>/g)].map(match => match[1]);
}

async function renderNotebook(manifest, entry) {
  const dom = new JSDOM(await fs.readFile(path.join(manifest.media, 'index.html'), 'utf8'), {
    runScripts: 'outside-only', url: 'https://export.invalid/',
  });
  const {window} = dom;
  const errors = [];
  let exported;
  window.addEventListener('error', event => errors.push(event.error));
  window.matchMedia = () => ({matches: false});
  window.HTMLElement.prototype.scrollIntoView = () => {};
  const schedule = window.setTimeout.bind(window);
  window.setTimeout = (callback, delay) => [250, 1000, 4000].includes(delay) ? 0 : schedule(callback, delay);
  const OriginalDate = window.Date;
  window.Date = class extends OriginalDate {
    constructor(...args) { super(...(args.length ? args : [manifest.timestamp])); }
  };
  const assetURL = url => {
    const parsed = new URL(url, 'https://export.invalid');
    const asset = entry.figures[parsed.searchParams.get('path')];
    assert.ok(asset && asset.sha256 === parsed.searchParams.get('sha256'), 'Missing or changed figure');
    return asset.url;
  };
  // The renderer's shared host interface, as the editor provides it.
  window.glitnirHost = {
    asset: async url => assetURL(url),
    saveHTML: async html => { exported = html; },
    fetch: async (url, options = {}) => {
      try {
        assert.equal(options.method || 'GET', 'GET', 'Export must never write or replay');
        const parsed = new URL(url, 'https://export.invalid');
        let json;
        if (url === '/api/notebook') json = entry.snapshot;
        else if (url === '/api/export/styles') json = {css: manifest.css};
        else if (parsed.pathname === '/api/view') {
          json = entry.drawings[`${parsed.searchParams.get('cell')}:${parsed.searchParams.get('line')}`];
          assert.ok(json, `Missing prepared diagram ${url}`);
        } else throw new Error(`Unexpected exporter request: ${url}`);
        return {ok: true, status: 200, json: async () => structuredClone(json)};
      } catch (error) { errors.push(error); throw error; }
    },
  };
  try {
    for (const script of rendererScripts(manifest.media)) {
      window.eval(await fs.readFile(path.join(manifest.media, script), 'utf8'));
    }
    const originalExport = window.glitnirExport;
    window.glitnirExport = async options => {
      // Glitnir drops live-editor URLs. Translate only known corpus references
      // through an inert HTTPS marker, then make them relative after export.
      rewriteReferences(options.content, manifest.notebooks);
      if (entry.claim_graph) {
        const model = window.glitnirWorkbench.claimGraphModel(entry.snapshot, null, null, false);
        linkClaimGraph(options.content, model);
      }
      return originalExport(options);
    };
    const deadline = Date.now() + 120_000;
    while (!window.document.querySelector('#doc .cell') || window.document.querySelector('.view-wait')) {
      if (errors.length) throw errors[0];
      if (Date.now() > deadline) throw new Error(`Renderer timed out: ${entry.path}`);
      await new Promise(resolve => setTimeout(resolve, 10));
    }
    window.document.getElementById('export-html').click();
    while (!exported) {
      if (errors.length) throw errors[0];
      if (Date.now() > deadline) throw new Error(`Export failed: ${entry.path}: ${window.document.body.textContent.slice(-1000)}`);
      await new Promise(resolve => setTimeout(resolve, 10));
    }
    assert.deepEqual(errors, []);
    const page = new JSDOM(exported);
    try {
      const doc = page.window.document;
      for (const link of doc.querySelectorAll('a[href^="https://gallery.invalid/"]')) {
        const target = new URL(link.href).pathname.slice(1);
        link.href = path.posix.relative(path.posix.dirname(entry.html), target);
      }
      if (entry.walkthrough || RESEARCH[entry.html]?.supplyBounds || entry.html.startsWith('control-theory/')) {
        linkMarkdown(doc, doc.querySelector('main'));
      }
      if (RESEARCH[entry.html]?.supplyBounds) {
        const displays = doc.querySelectorAll('.math-display');
        assert.equal(displays.length, 5);
        displays.forEach((display, index) => {
          const rows = stackSupply(display.querySelector('annotation').textContent, index);
          display.style.fontSize = 'clamp(16px, 5vw, 21px)';
          display.innerHTML = window.katex.renderToString(rows, {displayMode: true, strict: 'error'});
        });
      }
      const {equations, displayRows} = RESEARCH[entry.html] || {};
      if (equations || displayRows) {
        // Most projects stack the first model. A full list checks every display.
        const displays = doc.querySelectorAll('.math-display');
        if (displayRows) assert.equal(displays.length, displayRows.length);
        const counts = displayRows || [equations];
        counts.forEach((count, index) => {
          const model = displays[index];
          const rows = stackEquations(model.querySelector('annotation').textContent, RESEARCH[entry.html]);
          model.innerHTML = window.katex.renderToString(rows, {displayMode: true, strict: 'error'});
          assert.equal(model.querySelectorAll('mtr').length, count);
        });
      }
      if (entry.html === 'control-theory/SilentMoveNotebook.html' || entry.html === 'ocean-circulation/SaltNotebook.html') {
        doc.querySelectorAll('.math-display').forEach(display => {
          display.style.fontSize = 'clamp(16px, 5vw, 21px)';
        });
      }
      if (entry.html === 'control-theory/UnequalNotebook.html') {
        doc.querySelectorAll('.math-display').forEach((display, index) => {
          if (!index) return;
          const rows = stackTransfer(display.querySelector('annotation').textContent, index);
          display.style.fontSize = 'clamp(16px, 5vw, 21px)';
          display.innerHTML = window.katex.renderToString(rows, {displayMode: true, strict: 'error'});
        });
      }
      if (RESEARCH[entry.html]?.equilibriumPair) {
        const [, difference, equilibrium] = doc.querySelectorAll('.math-display');
        const loss = stackDifference(difference.querySelector('annotation').textContent);
        difference.innerHTML = window.katex.renderToString(loss, {displayMode: true, strict: 'error'});
        const rows = stackBounds(equilibrium.querySelector('annotation').textContent);
        equilibrium.innerHTML = window.katex.renderToString(rows, {displayMode: true, strict: 'error'});
      }
      if (RESEARCH[entry.html]?.pairedBounds) {
        const [, bounds, gap] = doc.querySelectorAll('.math-display');
        // This stand-alone inequality uses a 23px heading size, unlike the inline displays.
        // Leave room on narrow phones for font differences across browser platforms.
        gap.style.fontSize = 'clamp(16px, 5.5vw, 23px)';
        const rows = stackBounds(bounds.querySelector('annotation').textContent);
        bounds.innerHTML = window.katex.renderToString(rows, {displayMode: true, strict: 'error'});
      }
      const snapshot = doc.querySelector('.snapshot');
      snapshot.textContent = snapshot.textContent.replace(' · exported ', ' · source revision dated ');
      if (RESEARCH[entry.html]) showBindings(doc, entry.snapshot.project_claims, RESEARCH[entry.html]);
      addNotebookNavigation(doc, entry);
      if (entry.claim_graph) finalizeClaimGraph(doc);
      if (entry.derivation) addDerivation(doc, entry.derivation);
      let html = '<!doctype html>\n' + doc.documentElement.outerHTML;
      // The research exports are checked into Git. Drop blank template indentation.
      if (RESEARCH[entry.html]) html = html.replace(/^[ \t]+$/gm, '');
      validateExport(html, entry);
      return {html, title: doc.title};
    } finally { page.window.close(); }
  } finally { window.close(); }
}

function galleryItem(entry) {
  const title = escape(TITLES[entry.html] || entry.title);
  const guide = entry.walkthrough;
  const description = guide ? WALKTHROUGHS[guide.name] : DESCRIPTIONS[entry.html];
  const map = guide
    ? `<a class="walkthrough-map" href="${escape(guide.map)}" aria-label="Proof map for ${title}">Proof map →</a>`
    : '';
  return `<li><a class="notebook-title" href="${escape(entry.html)}">${title}</a><p>${escape(description || '')}</p>${map}</li>`;
}

function galleryIndex(manifest, entries) {
  const order = Object.keys(DESCRIPTIONS);
  const groups = Object.entries(TOPICS).map(([topic, title]) => {
    const notebooks = entries
      .filter(entry => entry.html.startsWith(topic + '/'))
      .sort((a, b) => order.indexOf(a.html) - order.indexOf(b.html));
    if (!notebooks.length) return '';
    return `<section id="${topic}" class="topic"><h2>${title}</h2><ul role="list">${notebooks.map(galleryItem).join('')}</ul></section>`;
  });
  const guided = entries.filter(entry => entry.walkthrough);
  if (guided.length) {
    groups.push(`<section id="walkthroughs" class="topic walkthroughs">
      <header><h2>Walkthroughs</h2><p class="note">Unchecked by Glitnir. Based on Lean projects from anthropics/formal-math.</p></header>
      <ul role="list">${guided.map(galleryItem).join('')}</ul></section>`);
  }
  return readFileSync(path.join(ROOT, 'gallery/index.html'), 'utf8')
    .replace('{{topics}}', () => groups.join('\n'))
    .replaceAll('{{repository}}', escape(manifest.repository))
    .replaceAll('{{revision}}', escape(manifest.revision));
}

async function copyGalleryAssets(output) {
  await fs.mkdir(path.join(output, 'assets'), {recursive: true});
  for (const asset of ['gimle.svg', 'favicon.svg', 'inter-regular.ttf', 'inter-medium.ttf', 'LICENSE-Inter.txt', 'page-analytics.js', 'public-nav.css', 'public-nav.js', 'glitnir.webp', 'verify-worker.webp', 'odin.webp']) {
    await fs.copyFile(path.join(ROOT, 'gallery/assets', asset), path.join(output, 'assets', asset));
  }
}

async function main(inputs, output) {
  const manifest = JSON.parse(await fs.readFile(inputs, 'utf8'));
  const entries = [];
  await fs.mkdir(output, {recursive: true});
  for (const entry of manifest.notebooks) {
    if (entry.walkthrough) assert.ok(WALKTHROUGHS[entry.walkthrough.name], `Undescribed walkthrough: ${entry.html}`);
    else {
      assert.ok(TOPICS[entry.html.split('/')[0]], `Unknown gallery topic: ${entry.html}`);
      assert.ok(DESCRIPTIONS[entry.html], `Undescribed notebook: ${entry.html}`);
    }
    const rendered = await renderNotebook(manifest, entry);
    const destination = path.join(output, entry.html);
    await fs.mkdir(path.dirname(destination), {recursive: true});
    await fs.writeFile(destination, rendered.html);
    // The walkthrough's committed clickable map, published beside its page.
    if (entry.walkthrough) await fs.copyFile(path.join(ROOT, entry.walkthrough.map), path.join(output, entry.walkthrough.map));
    entries.push({html: entry.html, title: rendered.title, source_url: entry.source_url,
      source_sha256: entry.snapshot.sha256, claims: entry.snapshot.project_claims.length,
      diagrams: entry.snapshot.views.length, unavailable_diagrams: (entry.diagram_errors || []).length,
      ...(entry.walkthrough ? {walkthrough: entry.walkthrough, unchecked_notice: entry.snapshot.preview.notice} : {})});
    console.log(`Exported ${entry.html}`);
  }
  await fs.writeFile(path.join(output, 'index.html'), galleryIndex(manifest, entries));
  await fs.copyFile(path.join(ROOT, 'gallery/gallery.css'), path.join(output, 'gallery.css'));
  await copyGalleryAssets(output);
  await fs.copyFile(path.join(ROOT, 'LICENSE'), path.join(output, 'LICENSE'));
  await fs.writeFile(path.join(output, '.nojekyll'), '');
  await fs.writeFile(path.join(output, 'manifest.json'), JSON.stringify({repository: manifest.repository, revision: manifest.revision, notebooks: entries}, null, 2) + '\n');
  require('./reader.cjs').applyReader(output);
}

module.exports = {copyGalleryAssets, addNotebookNavigation, validateExport, galleryIndex, linkMarkdown, renderNotebook, rendererScripts, rewriteReferences, WALKTHROUGHS};
if (require.main === module) main(...process.argv.slice(2)).catch(error => { console.error(error); process.exitCode = 1; });
