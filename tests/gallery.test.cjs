const assert = require('node:assert/strict');
const {test} = require('node:test');
const {JSDOM} = require('jsdom');
const {copyGalleryAssets, dropUnusedStyles, addNotebookNavigation, validateExport, galleryIndex, linkMarkdown, rendererScripts, rewriteReferences, WALKTHROUGHS} = require('../scripts/gallery/render.cjs');
const {mkdtempSync, readFileSync, writeFileSync} = require('node:fs');
const os = require('node:os');
const path = require('node:path');

test('export validation refuses missing claims, scripts and incomplete diagrams', () => {
  const entry = {snapshot: {sha256: 'abc', project_claims: [{name: 'first'}], views: []}};
  const valid = '<p>abc · Saved results, shown as recorded.</p><section id="cell-first">Open goal</section>';
  assert.doesNotThrow(() => validateExport(valid, entry));
  for (const html of [valid.replace('cell-first', 'lost'), valid.replace('shown as recorded', 'current'), valid + '<script>x()</script>', valid + '<p class="view-wait">Drawing</p>']) {
    assert.throws(() => validateExport(html, entry));
  }
});

test('an undrawn diagram is accepted only when declared unavailable and noted', () => {
  const drawn = '<section class="view-cell"><div class="view-body"><img src="data:image/svg+xml,x"></div></section>';
  const noted = '<section class="view-cell"><div class="note-line" data-tone="red">No drawing: failed</div></section>';
  const html = `<p>abc · Saved results, shown as recorded.</p>${drawn}${noted}`;
  const entry = errors => ({snapshot: {sha256: 'abc', project_claims: [], views: [{}, {}]}, diagram_errors: errors});
  assert.doesNotThrow(() => validateExport(html, entry(['1:9'])));
  assert.throws(() => validateExport(html, entry([])), /Diagram has no drawing/);
  assert.throws(() => validateExport(`<p>abc · Saved results, shown as recorded.</p>${drawn}<section class="view-cell"></section>`, entry(['1:9'])), /no note/);
});

test('gallery links survive a repository Pages prefix and escape notebook titles', () => {
  const html = galleryIndex({repository: 'owner/examples', revision: 'a'.repeat(40)}, [
    {html: 'basics/Test.html', title: '<img src=x>', source_url: 'https://github.com/owner/examples/blob/a/Test.lean'},
  ]);
  assert.ok(html.includes('href="basics/Test.html"'));
  assert.ok(html.includes('&lt;img src=x&gt;'));
  assert.ok(!html.includes('src=x>'));
  const dom = new JSDOM(html);
  try {
    const links = dom.window.document.querySelectorAll('.topic li a');
    assert.equal(links.length, 1);
    assert.equal(links[0].getAttribute('href'), 'basics/Test.html');
    assert.equal(links[0].textContent, '<img src=x>');
  } finally { dom.window.close(); }
});

test('known notebook cross-links survive export without rewriting external URLs', () => {
  const dom = new JSDOM('<a href="/?reference=ThreeState">Next</a><a href="https://other.invalid/?reference=ThreeState">External</a>');
  try {
    rewriteReferences(dom.window.document.body, [{snapshot: {file: 'ThreeState.lean'}, html: 'basics/ThreeState.html'}]);
    const links = dom.window.document.querySelectorAll('a');
    assert.equal(links[0].href, 'https://gallery.invalid/basics/ThreeState.html');
    assert.equal(links[1].href, 'https://other.invalid/?reference=ThreeState');
  } finally { dom.window.close(); }
});

test('notebook navigation preserves gallery and exact source links without changing content', () => {
  const dom = new JSDOM('<!doctype html><html><head></head><body><div class="app"><h1>Example</h1><p id="cell-first">Recorded claim</p></div></body></html>');
  const source = `https://github.com/owner/examples/blob/${'a'.repeat(40)}/examples/basics/A%22B.lean`;
  try {
    addNotebookNavigation(dom.window.document, {source_url: source, snapshot: {file: 'A"B.lean'}});
    const links = dom.window.document.querySelectorAll('.app > .gallery-nav a');
    assert.equal(links.length, 2);
    assert.equal(dom.window.document.documentElement.dataset.theme, 'light');
    assert.equal(dom.window.document.documentElement.style.colorScheme, 'light');
    assert.equal(links[0].getAttribute('href'), '../index.html#examples');
    assert.equal(links[1].getAttribute('href'), source);
    assert.equal(links[1].getAttribute('title'), 'View A"B.lean on GitHub');
    assert.equal(dom.window.document.querySelector('h1').textContent, 'Example');
    assert.equal(dom.window.document.getElementById('cell-first').textContent, 'Recorded claim');
    assert.equal(dom.window.document.querySelectorAll('script').length, 0);
  } finally { dom.window.close(); }
});


test('gallery provides related-product navigation without losing notebook entry points', () => {
  const html = galleryIndex({repository: 'owner/examples', revision: 'a'.repeat(40)}, [
    {html: 'basics/Parity.html'}, {html: 'circuits/LinearCircuitFibonacci.html'},
    {html: 'circuits/LinearCircuitJordan.html'},
  ]);
  const dom = new JSDOM(html);
  try {
    const doc = dom.window.document;
    assert.ok(doc.querySelector('nav[aria-label="Main navigation"] a[href="https://glitnir.gimlelabs.com/ide/"]'));
    assert.ok(doc.querySelector('a[href="https://gimlelabs.com/"]'));
    assert.equal(doc.querySelector('#basics a[href="basics/Parity.html"]').textContent, 'Why one flipped bit changes parity');
    assert.equal(doc.querySelector('footer a.setup').href, 'https://github.com/gimlelabs/glitnir/tree/main/examples/starter');
    assert.ok(doc.querySelector('a[href="circuits/LinearCircuitFibonacci.html"]'));
    assert.ok(doc.querySelector('a[href="circuits/LinearCircuitJordan.html"]'));
    assert.equal(doc.querySelector('.hero button'), null);
    const notes = doc.querySelectorAll('#public-nav a[href="https://gimlelabs.com/research-notes/"]');
    assert.deepEqual([...notes].map(link => link.textContent), ['Notes', 'Notes']);
    const intro = 'As we develop Gimle, we put it to work on interesting questions in dynamical systems. ' +
      'These are some of the discoveries it has made along the way.';
    assert.equal(doc.querySelector('.hero h1 + p').textContent, intro);
    assert.equal(doc.querySelector('meta[name="description"]').content, intro);
    assert.equal(doc.querySelector('.tabs a').hash, '#examples');
    const source = doc.querySelector('footer a');
    assert.equal(source.href, 'https://github.com/owner/examples');
    assert.match(source.textContent, /Notebook sources on GitHub/);
    assert.ok(doc.querySelector(`footer a[href="https://github.com/owner/examples/tree/${'a'.repeat(40)}"]`));
    assert.ok(doc.querySelector('.hero img[src="assets/stargazer.webp"]'));
    assert.equal(doc.querySelector('.previews, .byline, nav[aria-label="Topics"]'), null);
    assert.ok(doc.querySelector('link[rel="icon"][href="assets/favicon.svg"]'));
    assert.equal(doc.querySelectorAll('h1').length, 1);
    assert.equal(doc.querySelector('h1').textContent, 'Discoveries.');
    assert.equal(doc.querySelectorAll('script').length, 3);
    assert.ok(doc.querySelector('script[src="assets/page-analytics.js"][defer]'));
  } finally { dom.window.close(); }
});

test('gallery packages its local fonts, marks and font license for offline hosting', async () => {
  const fs = require('node:fs/promises');
  const os = require('node:os');
  const path = require('node:path');
  const output = await fs.mkdtemp(path.join(os.tmpdir(), 'glitnir-gallery-assets-'));
  try {
    await copyGalleryAssets(output);
    for (const asset of ['gimle.svg', 'favicon.svg', 'inter-regular.ttf', 'inter-medium.ttf', 'LICENSE-Inter.txt', 'page-analytics.js', 'public-nav.css', 'public-nav.js', 'glitnir.webp', 'verify-worker.webp', 'odin.webp']) {
      const source = await fs.readFile(path.join(__dirname, '../gallery/assets', asset));
      assert.deepEqual(await fs.readFile(path.join(output, 'assets', asset)), source);
    }
    await assert.rejects(fs.access(path.join(output, 'assets/triptych.webm')));
  } finally { await fs.rm(output, {recursive: true, force: true}); }
});

test('the renderer scripts are the ones its page lists, in page order', () => {
  // Glitnir 0.1.9 ships one workbench script; later releases list several. The gallery
  // must not name them: it loads whatever `index.html` loads, in that order.
  const pages = [
    ['<script src="/katex/katex.min.js"></script>\n<script src="/export.js"></script>\n<script src="/circuits.js"></script>\n<script src="/cards.js"></script>\n<script src="/app.js"></script>',
      ['katex/katex.min.js', 'export.js', 'circuits.js', 'cards.js', 'app.js']],
    ['<script src="/katex/katex.min.js"></script>\n<script src="/export.js"></script>\n<script src="/circuits.js"></script>\n<script src="/cards.js"></script>\n<!-- host scripts -->\n<script src="/workbench.js"></script>\n<script src="/figures.js"></script>\n<script src="/chrome.js"></script>',
      ['katex/katex.min.js', 'export.js', 'circuits.js', 'cards.js', 'workbench.js', 'figures.js', 'chrome.js']],
  ];
  for (const [tags, expected] of pages) {
    const media = mkdtempSync(path.join(os.tmpdir(), 'gallery-media-'));
    writeFileSync(path.join(media, 'index.html'), `<!doctype html><html><head></head><body><div class="app"></div>\n${tags}\n</body></html>`);
    assert.deepEqual(rendererScripts(media), expected);
  }
});

test('a walkthrough export must say it is unchecked and never shown as recorded', () => {
  const notice = 'Unchecked walkthrough. Its claims restate theorems of o/r (p) at commit abcdef0; this page shows no checking result.';
  const entry = {walkthrough: {name: 'eth', map: 'walkthroughs/eth/map.html'}, snapshot: {sha256: 'abc', project_claims: [], views: [], preview: {notice}}};
  const html = `<p class="snapshot">abc. ${notice} This static page does not check or update results.</p>`;
  assert.doesNotThrow(() => validateExport(html, entry));
  assert.throws(() => validateExport('<p>abc · Saved results, shown as recorded.</p>', entry), /unchecked/);
  assert.throws(() => validateExport(`${html}<p>Saved results, shown as recorded</p>`, entry), /no saved results/);
});

test('walkthrough pages link back two levels and to their map beside them', () => {
  const dom = new JSDOM('<!doctype html><html><head></head><body><div class="app"><h1>Walkthrough</h1></div></body></html>');
  const source = `https://github.com/owner/examples/blob/${'a'.repeat(40)}/walkthroughs/eth/EthWalkthrough.lean`;
  try {
    addNotebookNavigation(dom.window.document, {html: 'walkthroughs/eth/EthWalkthrough.html', source_url: source,
      snapshot: {file: 'EthWalkthrough.lean'}, walkthrough: {name: 'eth', map: 'walkthroughs/eth/map.html'}});
    const links = [...dom.window.document.querySelectorAll('.app > .gallery-nav a')].map(link => link.getAttribute('href'));
    assert.deepEqual(links, ['../../index.html#walkthroughs', 'map.html', source]);
  } finally { dom.window.close(); }
});

test('Markdown links to other sites become links outside code and mathematics', () => {
  const dom = new JSDOM('<main><p>See [`LICENSE`](https://example.invalid/LICENSE) and [the index]( https://example.invalid/i#L3)\'s entry.</p><p><code>[x](https://example.invalid/c)</code> <span class="math">[y](https://example.invalid/m)</span> [z](map.html)</p></main>');
  try {
    const doc = dom.window.document;
    linkMarkdown(doc, doc.querySelector('main'));
    const links = [...doc.querySelectorAll('a')];
    assert.deepEqual(links.map(link => link.getAttribute('href')), ['https://example.invalid/LICENSE', 'https://example.invalid/i#L3']);
    assert.equal(links[0].innerHTML, '<code>LICENSE</code>');
    assert.equal(links[1].textContent, 'the index');
    assert.equal(doc.querySelector('p').textContent, "See LICENSE and the index's entry.");
    assert.ok(doc.body.textContent.includes('[x](https://example.invalid/c)'));
    assert.ok(doc.body.textContent.includes('[y](https://example.invalid/m)'));
    assert.ok(doc.body.textContent.includes('[z](map.html)'));
  } finally { dom.window.close(); }
});

test('the gallery index lists walkthroughs in their own section with their maps', () => {
  const html = galleryIndex({repository: 'owner/examples', revision: 'a'.repeat(40)}, [
    {html: 'basics/Test.html', title: 'Test'},
    {html: 'walkthroughs/eth/EthWalkthrough.html', title: 'ETH <walkthrough>', walkthrough: {name: 'eth', map: 'walkthroughs/eth/map.html'}},
  ]);
  const dom = new JSDOM(html);
  try {
    const doc = dom.window.document;
    const section = doc.getElementById('walkthroughs');
    assert.equal(section.querySelector('h2').textContent, 'Walkthroughs');
    assert.ok(section.querySelector('header p').textContent.includes('Unchecked'));
    const title = section.querySelector('a.notebook-title');
    assert.equal(title.getAttribute('href'), 'walkthroughs/eth/EthWalkthrough.html');
    assert.equal(title.textContent, 'A proposed 3-SAT algorithm');
    assert.equal(section.querySelector('li p').textContent, WALKTHROUGHS.eth);
    assert.equal(section.querySelector('a.walkthrough-map').getAttribute('href'), 'walkthroughs/eth/map.html');
    assert.equal(doc.querySelectorAll('.topic:not(.walkthroughs) a[href^="walkthroughs/"]').length, 0);
    assert.match(section.querySelector('a.walkthrough-map').getAttribute('aria-label'), /3-SAT/);
    assert.equal(doc.querySelectorAll('.notebook-title').length, 2);
  } finally { dom.window.close(); }
});

test('the gallery index has no walkthrough section when none was exported', () => {
  const dom = new JSDOM(galleryIndex({repository: 'owner/examples', revision: 'a'.repeat(40)}, [{html: 'basics/Test.html', title: 'Test'}]));
  try {
    const doc = dom.window.document;
    assert.equal(doc.getElementById('walkthroughs'), null);
    assert.equal(doc.querySelector('nav[aria-label="Topics"] a[href="#walkthroughs"]'), null);
    assert.equal(doc.querySelector('#circuits'), null);
    assert.ok(!doc.documentElement.outerHTML.includes('{{'));
  } finally { dom.window.close(); }
});


test('the fluid notebooks form a topic with research and exact source links', () => {
  const cases = [
    ['ThreeWaves', 'three-waves'], ['OrderGap', 'verification-orders'],
    ['TransferRatio', 'transfer-ratio'], ['OctaveStaircase', 'octave-staircase'],
    ['CrowdedTransfers', 'crowded-transfers'],
  ];
  const entries = cases.map(([name]) => ({html: 'navier-stokes/' + name + 'Notebook.html'}));
  const index = new JSDOM(galleryIndex({repository: 'owner/examples', revision: 'abc'}, entries));
  try {
    const topic = index.window.document.querySelector('#navier-stokes');
    assert.equal(topic?.querySelector('h2').textContent, 'Navier–Stokes');
    assert.deepEqual([...topic.querySelectorAll('li .notebook-title')].map(a => a.getAttribute('href')), entries.map(e => e.html));
    for (const p of topic.querySelectorAll('li p')) assert.ok(p.textContent.length > 30);
  } finally { index.window.close(); }
  for (const [i, [name, slug]] of cases.entries()) {
    const dom = new JSDOM('<div class="app"></div>');
    try {
      const file = name + 'Notebook.lean';
      const source = 'https://github.com/owner/examples/blob/' + 'a'.repeat(40) + '/research/navier-stokes/PeriodicFlow/' + file;
      addNotebookNavigation(dom.window.document, {...entries[i], source_url: source, snapshot: {file}});
      const links = [...dom.window.document.querySelectorAll('.gallery-nav a')].map(a => a.getAttribute('href'));
      assert.deepEqual(links, ['../discoveries/' + slug + '/index.html', source]);
    } finally { dom.window.close(); }
  }
});

test('each published notebook appears once, with parity first under Short proofs', () => {
  const {readdirSync} = require('node:fs');
  const entries = ['examples/linear-systems/examples', 'examples/basics/examples'].flatMap(folder =>
    readdirSync(path.join(__dirname, '..', folder), {withFileTypes: true})
      .filter(item => item.isDirectory()).flatMap(item =>
        readdirSync(path.join(__dirname, '..', folder, item.name))
          .filter(file => file.endsWith('.lean'))
          .map(file => ({html: `${item.name}/${file.replace('.lean', '.html')}`, title: file}))));
  const dom = new JSDOM(galleryIndex({repository: 'owner/examples', revision: 'abc'}, entries));
  try {
    const d = dom.window.document;
    assert.equal(d.querySelectorAll('.notebook-title').length, entries.length);
    assert.equal(d.querySelectorAll('a[href="basics/Parity.html"]').length, 1);
    assert.deepEqual([...d.querySelectorAll('#basics .notebook-title')].map(a => a.getAttribute('href')),
      ['basics/Parity.html', 'basics/Starter.html', 'basics/InsertionSort.html', 'basics/ScalarDecay.html']);
    for (const item of d.querySelectorAll('.topic li')) {
      assert.ok(item.querySelector('p')?.textContent.length > 30, item.textContent);
    }
    for (const topic of d.querySelectorAll('.topic')) {
      assert.ok(topic.querySelector('h2'), topic.id);
    }
  } finally { dom.window.close(); }
});

test('offline derivation nests recorded branches and links to the source line', () => {
  const {addDerivation} = require('../scripts/gallery/derivation.cjs');
  const dom = new JSDOM('<section id="cell-InsertionSort.insert_sorted"></section><div id="source-L50"></div><div id="source-L53"></div>');
  try {
    const doc = dom.window.document;
    addDerivation(doc, {claim: 'InsertionSort.insert_sorted', steps: [
      {id: 0, parent: null, line: 50, text: 'induction xs', before: ['⊢ P'], after: ['⊢ Q', '⊢ R']},
      {id: 1, parent: null, branch: true, line: 51, before: ['case cons\n⊢ Q']},
      {id: 2, parent: 1, branch: true, line: 52, before: ['case pos\n⊢ Q']},
      {id: 3, parent: 2, line: 53, text: 'exact h', before: ['⊢ <img onerror=alert(1)>'], after: []},
    ]});
    const derivation = doc.querySelector('#cell-InsertionSort\\.insert_sorted > details');
    assert.ok(derivation);
    assert.equal(derivation.open, false);
    assert.match(derivation.textContent, /Recorded goals/);
    const nested = derivation.querySelector('.derivation-branch .derivation-branch .derivation-step');
    assert.match(nested.textContent, /Goals before.*⊢ <img onerror=alert\(1\)>/s);
    assert.match(nested.textContent, /Goals after.*No goals remain/s);
    assert.equal(nested.querySelector('a').getAttribute('href'), '#source-L53');
    assert.equal(doc.querySelectorAll('script,img,[onerror]').length, 0);
  } finally { dom.window.close(); }
});

test('the offline claim graph links visual nodes and listed dependencies to exact theorem cards', () => {
  const {linkClaimGraph} = require('../scripts/gallery/claim-graph.cjs');
  const dom = new JSDOM(`<div id="preview">
    <section class="proof-graph-export"><header><h2>Recorded proof graph</h2><p>Arrows point up.</p></header>
      <svg class="proof-map" role="img">
        <path class="proof-edge" d="M500,250 C500,166 380,166 380,85"></path>
        <g class="proof-node" data-graph-name="Sort.helper"><circle class="proof-node-status"></circle></g>
        <g class="proof-node" data-graph-name="Sort.correct"></g>
      </svg>
    </section>
    <section id="cell-Sort.helper"></section><section id="cell-Sort.correct"></section>
  </div>`);
  try {
    const doc = dom.window.document;
    const helper = {id: 'local:Sort.helper', name: 'Sort.helper', label: 'helper'};
    const correct = {id: 'local:Sort.correct', name: 'Sort.correct', label: 'correct'};
    linkClaimGraph(doc.getElementById('preview'), {
      byId: new Map([[helper.id, helper], [correct.id, correct]]),
      dependencies: new Map([[helper.id, []], [correct.id, [helper.id]]]),
    });
    const graph = doc.getElementById('claim-graph');
    assert.equal(graph.querySelector('h2').textContent, 'Claim graph');
    assert.equal(graph.querySelector('svg').getAttribute('role'), 'group');
    assert.match(graph.querySelector('.proof-edge').getAttribute('d'), /^M500,250 V137 .* V85$/);
    assert.equal(graph.querySelectorAll('.proof-node-status').length, 0);
    const links = [...graph.querySelectorAll('svg a')];
    assert.deepEqual(links.map(link => link.getAttribute('href')), ['#cell-Sort.helper', '#cell-Sort.correct']);
    assert.equal(links[1].getAttribute('aria-description'), 'Uses helper');
    const direct = graph.querySelector('.claim-graph-list li:last-child');
    assert.equal(direct.querySelector('.claim-graph-uses a').getAttribute('href'), '#cell-Sort.helper');
    assert.equal(doc.querySelectorAll('script,[onclick]').length, 0);
  } finally { dom.window.close(); }
});

test('native export tabs keep the reviewed insertion sort derivation and one linked graph', () => {
  const {addDerivation} = require('../scripts/gallery/derivation.cjs');
  const {linkClaimGraph} = require('../scripts/gallery/claim-graph.cjs');
  const dom = new JSDOM(`<div class="app">
    <nav class="export-tabs"><a href="#claim-graph">Claim graph</a><a href="#source-view">Source</a></nav>
    <section class="proof-graph-export" id="claim-graph">
      <svg class="proof-map"><a href="#cell-Sort.sorted"><g class="proof-node"></g></a></svg>
      <ul class="export-dependencies"></ul>
    </section>
    <main class="document-pane"><section id="cell-Sort.sorted"></section></main>
  </div>`);
  try {
    const doc = dom.window.document;
    linkClaimGraph(doc.querySelector('.app'), {});
    addNotebookNavigation(doc, {source_url: 'https://example.com', snapshot: {file: 'Sort.lean'}, claim_graph: true, derivation: {}});
    addDerivation(doc, {claim: 'Sort.sorted', steps: []});
    assert.equal(doc.querySelectorAll('svg a').length, 1);
    assert.equal(doc.querySelectorAll('a[href="#claim-graph"]').length, 1);
    assert.equal(doc.querySelectorAll('nav a[href="#insertion-sort-derivation"]').length, 1);
    assert.ok(doc.querySelector('.alternate-pane #insertion-sort-derivation'));
    assert.ok(doc.getElementById('insertion-sort-derivation').open);
    assert.ok(doc.querySelector('.derivation-body a[href="#cell-Sort.sorted"]'));
    assert.ok(doc.querySelector('main a[href="#insertion-sort-derivation"]'));
  } finally { dom.window.close(); }
});

test('gallery header includes the public product and account destinations', () => {
  const dom = new JSDOM(galleryIndex({repository: 'owner/examples', revision: 'abc'}, []));
  try {
    const nav = dom.window.document.querySelector('#public-nav');
    assert.ok(nav);
    for (const url of ['glitnir.gimlelabs.com/ide/', 'glitnir.gimlelabs.com/verify/', 'app.gimlelabs.com/odin', 'app.gimlelabs.com/signin', 'gimlelabs.com/about/']) {
      assert.ok(nav.querySelector(`a[href="https://${url}"]`));
    }
  } finally { dom.window.close(); }
});

test('reader preserves proof content and saved evidence while shortening the heading', () => {
  const {reader} = require('../scripts/gallery/reader.cjs');
  const body = '<div class="doc-inner"><p>Original &amp; proof</p></div>';
  const page = '<head></head><body><header class="heading"><div class="export-brand">File</div><h1>Test</h1>' +
    '<div class="export-status">3 proofs passed the last kernel check · Saved results</div>' +
    '<details><summary>Export details</summary><p class="snapshot">Saved results</p></details></header>' +
    '<nav class="export-outline"><h2>Contents</h2><a href="#x">x</a></nav>' + body + '</body>';
  const html = reader(page);
  assert.ok(html.includes(body));
  const doc = new JSDOM(html).window.document;
  assert.equal(doc.querySelector('.heading summary').textContent, 'Saved check · 3 proofs passed');
  assert.equal(doc.querySelector('.snapshot').textContent, 'Saved results');
  assert.equal(doc.querySelector('.jump a').getAttribute('href'), '#x');
  assert.equal(doc.querySelector('script'), null);
  assert.throws(() => reader(html));
  const incomplete = page.replace(body, '<span class="pill" data-tone="amber">Contains sorry</span>');
  assert.match(reader(incomplete), /<summary>Saved results · Includes an unfinished claim<\/summary>/);
  assert.match(reader(page.replace('3 proofs passed the last kernel check', 'Unchecked walkthrough.')), /<summary>Unchecked walkthrough<\/summary>/);
});

test('both proof maps keep their graph, data, and links back to their own walkthrough', () => {
  const {proofMap} = require('../scripts/gallery/reader.cjs');
  const {readFileSync} = require('node:fs');
  for (const name of ['eth', '3sum-apsp']) {
    const original = readFileSync(path.join(__dirname, '..', 'walkthroughs', name, 'map.html'), 'utf8');
    const page = proofMap(original, name, 'Example.html');
    for (const pattern of [/<svg [\s\S]*?<\/svg>/, /<script type="application\/json"[\s\S]*?<\/script>/]) {
      assert.ok(page.includes(original.match(pattern)[0]));
    }
    const doc = new JSDOM(page).window.document;
    assert.ok(doc.querySelector('nav a[href="Example.html"]'));
    assert.ok(doc.querySelector('select[aria-label]'));
    assert.match(doc.querySelector('header').textContent, /Unchecked/);
    assert.throws(() => proofMap(page, name, 'Example.html'));
  }
});

test('the vibration reader separates inline proofs from the exact statements', () => {
  const {RESEARCH, showBindings} = require('../scripts/gallery/research.cjs');
  const spec = RESEARCH['control-theory/SilentMoveNotebook.html'];
  const source = readFileSync(spec.folder + '/SilentMoveNotebook.lean', 'utf8');
  const {claims} = JSON.parse(readFileSync(spec.folder + '/SilentMoveNotebook.glitnir.json', 'utf8'));
  const declarations = claims.map(c => source.split('\n').slice(c.start_line - 1, c.end_line).join('\n'));
  const dom = new JSDOM(claims.map(() => '<div class="project-claim"><article class="claim">' +
    '<dfn><code></code></dfn><div class="claim-statement"></div>' +
    '<div class="statement-expansion"><div class="formal-expression"></div></div>' +
    '<div class="card-source"><pre></pre></div></article></div>').join(''));
  try {
    const doc = dom.window.document;
    doc.querySelectorAll('.claim').forEach((card, i) => {
      card.querySelector('code').textContent = claims[i].name.split('.').at(-1);
      card.querySelector('pre').textContent = declarations[i];
    });
    showBindings(doc, claims, spec);
    assert.deepEqual([...doc.querySelectorAll('.claim-statement .signature')].map(el => el.textContent),
      declarations.map(source => source.split('\n').slice(1).join('\n').split(' :=')[0]));
  } finally { dom.window.close(); }
});

test('inline proof terms do not truncate local definitions', () => {
  const {showBindings} = require('../scripts/gallery/research.cjs');
  const source = 'theorem demo :\n    let x := 2\n    x = 2 := rfl';
  const dom = new JSDOM(`<div class="project-claim"><article class="claim">
    <dfn><code>demo</code></dfn><div class="claim-statement">let x</div>
    <div class="card-source"><pre>${source}</pre></div></article></div>`);
  try {
    const doc = dom.window.document;
    showBindings(doc, [{name: 'Example.demo'}], {wrapStatements: true, inlineProofs: true});
    assert.equal(doc.querySelector('.signature').textContent, source.split(' := rfl')[0]);
    assert.equal(doc.querySelector('.card-source pre').textContent, source);
  } finally { dom.window.close(); }
});

test('research cards show the entire statement after a let binding and retain the evidence', () => {
  const {showBindings} = require('../scripts/gallery/research.cjs');
  const source = 'theorem demo :\n    let x := 2\n    x = 2 := by\n  rfl';
  const dom = new JSDOM(`<div class="project-claim"><article class="claim">
    <dfn><code>demo</code></dfn><div class="claim-statement">let x</div>
    <div class="card-source"><pre>${source}</pre></div></article></div>`);
  try {
    const doc = dom.window.document;
    showBindings(doc, [{name: 'Example.demo'}]);
    assert.equal(doc.querySelector('.signature').textContent, source.split(' := by')[0]);
    assert.equal(doc.querySelector('.card-source pre').textContent, source);
    assert.throws(() => showBindings(doc, [{name: 'Example.other'}]));
  } finally { dom.window.close(); }
});

test('the missing bit reader wraps the exact Lean statement even without a let binding', () => {
  const {RESEARCH, showBindings} = require('../scripts/gallery/research.cjs');
  const source = 'theorem demo (τ : ℝ) : τ = τ := by\n  rfl';
  const dom = new JSDOM(`<div class="project-claim"><article class="claim">
    <dfn><code>demo</code></dfn><div class="claim-statement">Preview</div>
    <div class="statement-expansion"><div class="formal-expression">Display</div></div>
    <div class="card-source"><pre>${source}</pre></div></article></div>`);
  try {
    const doc = dom.window.document;
    const claims = [{name: 'Example.demo', statement_expansion: {text: '∀ (τ : Real), Eq τ τ'}}];
    showBindings(doc, claims, RESEARCH['biochemical/SAIFResources.html']);
    assert.equal(doc.querySelector('.claim-statement').textContent, 'Preview');
    showBindings(doc, claims, RESEARCH['biochemical/MissingBitNotebook.html']);
    assert.equal(doc.querySelector('.signature').textContent, source.split(' := by')[0]);
    assert.equal(doc.querySelector('.statement-expansion pre').textContent, claims[0].statement_expansion.text);
    assert.equal(doc.querySelector('.card-source pre').textContent, source);
  } finally { dom.window.close(); }
});

test('the portable research reader links the current Lake project and the checked source revision', () => {
  const {portableReader} = require('../scripts/gallery/research.cjs');
  const revision = 'a'.repeat(40);
  const html = 'navier-stokes/ThreeWavesNotebook.html';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/navier-stokes/PeriodicFlow/ThreeWavesNotebook.lean`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 6};
  const page = `<html><head></head><body><nav class="gallery-nav"><a class="gallery-back" href="../discoveries/three-waves/index.html" aria-label="Back to discovery"><span>Back to discovery</span></a><a class="gallery-source" href="${source_url}"><span>GitHub ↗</span></a></nav><summary>Saved check · 6 proofs passed</summary><p class="snapshot">source SHA-256 abc</p></body></html>`;
  const portable = portableReader(page, entry, revision);
  assert.ok(portable.includes('name="robots" content="noindex"'));
  assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/navier-stokes">Lean project</a>`));
  assert.ok(!portable.includes('.zip'));
  assert.ok(portable.includes('href="https://notebooks.gimlelabs.com/discoveries/three-waves/"'));
  assert.ok(portable.includes(source_url));
  assert.ok(portable.includes('>Lean file ↗</span>'));
  assert.ok(portable.endsWith(page.slice(page.indexOf('<summary>'))));
  assert.ok(!portable.includes('../index.html'));
  assert.throws(() => portableReader(page, entry, 'main'));
  assert.throws(() => portableReader(page, {...entry, source_sha256: 'bad'}, revision));
  assert.throws(() => portableReader(page, {...entry, claims: 7}, revision));
});

test('control theory publishes the stronger link reader with its current project', () => {
  const {portableReader, readerPages} = require('../scripts/gallery/research.cjs');
  const revision = 'd'.repeat(40);
  const html = 'control-theory/UnequalNotebook.html';
  const file = 'UnequalNotebook.lean';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/control-theory/a-stronger-link/${file}`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 5, snapshot: {file}};
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, [entry]));
  const dom = new JSDOM('<div class="app"></div><summary>Saved check · 5 proofs passed</summary><p>source SHA-256 abc</p>');
  try {
    assert.deepEqual(readerPages('a-stronger-link'), [html]);
    const topic = index.window.document.querySelector('#control-theory');
    assert.equal(topic?.querySelector('h2').textContent, 'Control theory');
    const title = topic.querySelector('li a');
    assert.equal(title.textContent, 'When can a stronger middle link make transfer worse?');
    assert.equal(topic.querySelector('.notebook-title').getAttribute('href'), html);
    assert.match(topic.querySelector('li p').textContent, /both pulses/);
    addNotebookNavigation(dom.window.document, entry);
    const page = dom.serialize();
    const portable = portableReader(page, entry, revision);
    const note = 'https://notebooks.gimlelabs.com/discoveries/a-stronger-link/';
    assert.ok(portable.includes('href="' + note + '"'));
    assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/control-theory/a-stronger-link">Lean project</a>`));
    assert.ok(!portable.includes('.zip'));
    assert.ok(portable.includes('href="' + source_url + '"'));
    assert.throws(() => portableReader(page, {...entry, claims: 7}, revision));
    assert.throws(() => portableReader(page, entry, 'e'.repeat(40)));
  } finally { index.window.close(); dom.window.close(); }
});

test('an exported page keeps only the style rules it can use', () => {
  const kept = '.claim { a: b; }\n.claim:not(.open) b { a: b; }\n.gone, .claim { a: b; }\n.gone:is(.claim, b) { a: b; }\n@media print {\n  .gone { a: b; }\n}\n';
  const dom = new JSDOM('<style>' + kept + '.gone { a: b; }\n.claim .gone { a: b; }\n</style><p class="claim"></p>');
  try {
    dropUnusedStyles(dom.window.document);
    assert.equal(dom.window.document.querySelector('style').textContent, kept);
  } finally { dom.window.close(); }
});

test('control theory publishes the next mode reader with its current project', () => {
  const {portableReader, readerPages} = require('../scripts/gallery/research.cjs');
  const revision = 'd'.repeat(40);
  const html = 'control-theory/SilentMoveNotebook.html';
  const file = 'SilentMoveNotebook.lean';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/control-theory/the-next-mode/${file}`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 14, snapshot: {file}};
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, [entry]));
  const dom = new JSDOM('<div class="app"></div><summary>Saved check · 14 proofs passed</summary><p>source SHA-256 abc</p>');
  try {
    assert.deepEqual(readerPages('the-next-mode'), [html]);
    const topic = index.window.document.querySelector('#control-theory');
    assert.equal(topic?.querySelector('h2').textContent, 'Control theory');
    const title = topic.querySelector('li a');
    assert.equal(title.textContent, 'The next mode rings');
    assert.equal(topic.querySelector('.notebook-title').getAttribute('href'), html);
    assert.match(topic.querySelector('li p').textContent, /third ring/);
    addNotebookNavigation(dom.window.document, entry);
    const page = dom.serialize();
    const portable = portableReader(page, entry, revision);
    const note = 'https://notebooks.gimlelabs.com/discoveries/the-next-mode/';
    assert.ok(portable.includes('href="' + note + '"'));
    assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/control-theory/the-next-mode">Lean project</a>`));
    assert.ok(!portable.includes('.zip'));
    assert.ok(portable.includes('href="' + source_url + '"'));
    assert.throws(() => portableReader(page, {...entry, claims: 7}, revision));
    assert.throws(() => portableReader(page, entry, 'e'.repeat(40)));
  } finally { index.window.close(); dom.window.close(); }
});

test('control theory publishes the switching reader with its current project', () => {
  const {portableReader, readerPages} = require('../scripts/gallery/research.cjs');
  const revision = 'd'.repeat(40);
  const html = 'control-theory/SwitchNotebook.html';
  const file = 'SwitchNotebook.lean';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/control-theory/when-to-switch/${file}`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 7, snapshot: {file}};
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, [entry]));
  const dom = new JSDOM('<div class="app"></div><summary>Saved check · 7 proofs passed</summary><p>source SHA-256 abc</p>');
  try {
    assert.deepEqual(readerPages('when-to-switch'), [html]);
    const topic = index.window.document.querySelector('#control-theory');
    assert.equal(topic?.querySelector('h2').textContent, 'Control theory');
    const title = topic.querySelector('li a');
    assert.equal(title.textContent, 'How long must a system stay before it can switch?');
    assert.equal(topic.querySelector('.notebook-title').getAttribute('href'), html);
    assert.match(topic.querySelector('li p').textContent, /exact minimum stay/);
    addNotebookNavigation(dom.window.document, entry);
    const page = dom.serialize();
    const portable = portableReader(page, entry, revision);
    const note = 'https://notebooks.gimlelabs.com/discoveries/when-to-switch/';
    assert.ok(portable.includes('href="' + note + '"'));
    assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/control-theory/when-to-switch">Lean project</a>`));
    assert.ok(!portable.includes('.zip'));
    assert.ok(portable.includes('href="' + source_url + '"'));
    assert.throws(() => portableReader(page, {...entry, claims: 8}, revision));
    assert.throws(() => portableReader(page, entry, 'e'.repeat(40)));
  } finally { index.window.close(); dom.window.close(); }
});

test('control theory publishes the grid reader with its current project', () => {
  const {portableReader, readerPages} = require('../scripts/gallery/research.cjs');
  const revision = 'd'.repeat(40);
  const html = 'control-theory/GridNotebook.html';
  const file = 'GridNotebook.lean';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/control-theory/the-heavier-line/${file}`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 7, snapshot: {file}};
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, [entry]));
  const dom = new JSDOM('<div class="app"></div><summary>Saved check · 7 proofs passed</summary><p>source SHA-256 abc</p>');
  try {
    assert.deepEqual(readerPages('the-heavier-line'), [html]);
    const topic = index.window.document.querySelector('#control-theory');
    assert.equal(topic?.querySelector('h2').textContent, 'Control theory');
    const title = topic.querySelector('li a');
    assert.equal(title.textContent, 'A stronger line can stop a grid from settling');
    assert.equal(topic.querySelector('.notebook-title').getAttribute('href'), html);
    assert.match(topic.querySelector('li p').textContent, /twice the capacity/);
    addNotebookNavigation(dom.window.document, entry);
    const page = dom.serialize();
    const portable = portableReader(page, entry, revision);
    const note = 'https://notebooks.gimlelabs.com/discoveries/the-heavier-line/';
    assert.ok(portable.includes('href="' + note + '"'));
    assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/control-theory/the-heavier-line">Lean project</a>`));
    assert.ok(!portable.includes('.zip'));
    assert.ok(portable.includes('href="' + source_url + '"'));
    assert.throws(() => portableReader(page, {...entry, claims: 8}, revision));
    assert.throws(() => portableReader(page, entry, 'e'.repeat(40)));
  } finally { index.window.close(); dom.window.close(); }
});

test('the salinity comparison keeps both complete state sequences on phone-sized rows', () => {
  const {RESEARCH, stackEquations} = require('../scripts/gallery/research.cjs');
  const spec = RESEARCH['ocean-circulation/SaltNotebook.html'];
  const source = readFileSync(spec.folder + '/SaltNotebook.lean', 'utf8');
  const displays = Array.from(source.matchAll(/\$\$([\s\S]*?)\$\$/g), match => match[1]);
  assert.ok(stackEquations(displays[1]).includes('\\longrightarrow'));
  const rows = stackEquations(displays[1], spec);
  assert.equal(rows, '\\begin{gathered}-1 \\to -3/8 \\to 23/36 \\to 32/13,' +
    '\\\\-1 \\to -1/3 \\to 3/17 \\to 23/31.\\end{gathered}');
});

test('ocean circulation publishes the same freshwater reader with its current project', () => {
  const {portableReader, readerPages} = require('../scripts/gallery/research.cjs');
  const revision = 'd'.repeat(40);
  const html = 'ocean-circulation/SaltNotebook.html';
  const file = 'SaltNotebook.lean';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/ocean-circulation/same-freshwater/${file}`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 9, snapshot: {file}};
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, [entry]));
  const dom = new JSDOM('<div class="app"></div><summary>Saved check · 9 proofs passed</summary><p>source SHA-256 abc</p>');
  try {
    assert.deepEqual(readerPages('same-freshwater'), [html]);
    const topic = index.window.document.querySelector('#ocean-circulation');
    assert.equal(topic?.querySelector('h2').textContent, 'Ocean circulation');
    const title = topic.querySelector('li a');
    assert.equal(title.textContent, 'The same freshwater, in a different order');
    assert.equal(topic.querySelector('.notebook-title').getAttribute('href'), html);
    assert.match(topic.querySelector('li p').textContent, /reverses the current/);
    addNotebookNavigation(dom.window.document, entry);
    const page = dom.serialize();
    const portable = portableReader(page, entry, revision);
    const note = 'https://notebooks.gimlelabs.com/discoveries/same-freshwater/';
    assert.ok(portable.includes('href="' + note + '"'));
    assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/ocean-circulation/same-freshwater">Lean project</a>`));
    assert.ok(!portable.includes('.zip'));
    assert.ok(portable.includes('href="' + source_url + '"'));
    assert.throws(() => portableReader(page, {...entry, claims: 7}, revision));
    assert.throws(() => portableReader(page, entry, 'e'.repeat(40)));
  } finally { index.window.close(); dom.window.close(); }
});

test('stochastic systems connects the checked first-exit proof with its note', () => {
  const {portableReader, readerPages} = require('../scripts/gallery/research.cjs');
  const revision = 'd'.repeat(40);
  const html = 'stochastic-systems/FirstExitNotebook.html';
  const file = 'FirstExitNotebook.lean';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/stochastic-systems/stopping-the-cubic/${file}`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 11, snapshot: {file}};
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, [entry]));
  const dom = new JSDOM('<div class="app"></div><summary>Saved check · 11 proofs passed</summary><p>source SHA-256 abc</p>');
  try {
    assert.deepEqual(readerPages('stopping-the-cubic'), [html]);
    const topic = index.window.document.querySelector('#stochastic-systems');
    assert.equal(topic?.querySelector('h2').textContent, 'Stochastic systems');
    const title = topic.querySelector('li a');
    assert.equal(title.textContent, 'How likely is a noisy system to reach four?');
    assert.equal(topic.querySelector('.notebook-title').getAttribute('href'), html);
    assert.match(topic.querySelector('li p').textContent, /between readings/);
    addNotebookNavigation(dom.window.document, entry);
    const page = dom.serialize();
    const portable = portableReader(page, entry, revision);
    const note = 'https://notebooks.gimlelabs.com/discoveries/stopping-the-cubic/';
    assert.ok(portable.includes('href="' + note + '"'));
    assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/stochastic-systems/stopping-the-cubic">Lean project</a>`));
    assert.ok(!portable.includes('.zip'));
    assert.ok(portable.includes('href="' + source_url + '"'));
    assert.throws(() => portableReader(page, {...entry, claims: 10}, revision));
    assert.throws(() => portableReader(page, entry, 'e'.repeat(40)));
  } finally { index.window.close(); dom.window.close(); }
});

test('orbital mechanics publishes one checked full period reader with its current project', () => {
  const {portableReader, readerPages} = require('../scripts/gallery/research.cjs');
  const revision = 'd'.repeat(40);
  const html = 'orbital-mechanics/FullOrbitNotebook.html';
  const file = 'FullOrbitNotebook.lean';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/orbital-mechanics/full-orbit/${file}`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 8, snapshot: {file}};
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, [entry]));
  const dom = new JSDOM('<div class="app"></div><summary>Saved check · 8 proofs passed</summary><p>source SHA-256 abc</p>');
  try {
    assert.deepEqual(readerPages('full-orbit'), [html]);
    const topic = index.window.document.querySelector('#orbital-mechanics');
    assert.equal(topic?.querySelector('h2').textContent, 'Orbital mechanics');
    const title = topic.querySelector('li a');
    assert.equal(title.textContent, 'One orbit is the exact limit for two bursts');
    assert.equal(topic.querySelector('.notebook-title').getAttribute('href'), html);
    assert.match(topic.querySelector('li p').textContent, /final orbit/);
    addNotebookNavigation(dom.window.document, entry);
    const page = dom.serialize();
    const portable = portableReader(page, entry, revision);
    const note = 'https://notebooks.gimlelabs.com/discoveries/full-orbit/';
    assert.ok(portable.includes('href="' + note + '"'));
    assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/orbital-mechanics/full-orbit">Lean project</a>`));
    assert.ok(!portable.includes('.zip'));
    assert.ok(portable.includes('href="' + source_url + '"'));
    assert.throws(() => portableReader(page, {...entry, claims: 7}, revision));
    assert.throws(() => portableReader(page, entry, 'e'.repeat(40)));
  } finally { index.window.close(); dom.window.close(); }
});

test('orbital mechanics publishes one checked stellar wind reader with its current project', () => {
  const {portableReader, readerPages} = require('../scripts/gallery/research.cjs');
  const revision = 'd'.repeat(40);
  const html = 'orbital-mechanics/StellarWindNotebook.html';
  const file = 'StellarWindNotebook.lean';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/orbital-mechanics/stellar-wind/${file}`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 8, snapshot: {file}};
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, [entry]));
  const dom = new JSDOM('<div class="app"></div><summary>Saved check · 8 proofs passed</summary><p>source SHA-256 abc</p>');
  try {
    assert.deepEqual(readerPages('stellar-wind'), [html]);
    const topic = index.window.document.querySelector('#orbital-mechanics');
    assert.equal(topic?.querySelector('h2').textContent, 'Orbital mechanics');
    const title = topic.querySelector('li a');
    assert.equal(title.textContent, 'Can reversing two bursts let a planet escape?');
    assert.equal(topic.querySelector('.notebook-title').getAttribute('href'), html);
    assert.match(topic.querySelector('li p').textContent, /60%/);
    addNotebookNavigation(dom.window.document, entry);
    const page = dom.serialize();
    const portable = portableReader(page, entry, revision);
    const note = 'https://notebooks.gimlelabs.com/discoveries/stellar-wind/';
    assert.ok(portable.includes('href="' + note + '"'));
    assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/orbital-mechanics/stellar-wind">Lean project</a>`));
    assert.ok(!portable.includes('.zip'));
    assert.ok(portable.includes('href="' + source_url + '"'));
    assert.throws(() => portableReader(page, {...entry, claims: 7}, revision));
    assert.throws(() => portableReader(page, entry, 'e'.repeat(40)));
  } finally { index.window.close(); dom.window.close(); }
});

test('long transfer estimates break at operators without losing a term', () => {
  const {RESEARCH, stackTransfer} = require('../scripts/gallery/research.cjs');
  const spec = RESEARCH['control-theory/UnequalNotebook.html'];
  const source = readFileSync(spec.folder + '/UnequalNotebook.lean', 'utf8');
  const displays = Array.from(source.matchAll(/\$\$([\s\S]*?)\$\$/g), match => match[1]);
  for (const [index, rows] of [[1, 3], [5, 2], [6, 2]]) {
    const stacked = stackTransfer(displays[index], index);
    assert.equal(stacked.split('\\\\').length, rows);
    const joined = stacked.replace('\\begin{gathered}', '').replace('\\end{gathered}', '').replaceAll('\\\\{}', '');
    assert.equal(joined, displays[index]);
  }
});

test('first exit breaks only the paired calculations on small screens', () => {
  const {RESEARCH, stackEquations} = require('../scripts/gallery/research.cjs');
  const spec = RESEARCH['stochastic-systems/FirstExitNotebook.html'];
  const source = readFileSync(spec.folder + '/FirstExitNotebook.lean', 'utf8');
  const displays = Array.from(source.matchAll(/\$\$([\s\S]*?)\$\$/g), match => match[1]);
  assert.deepEqual(spec.displayRows, [0, 2, 2, 0, 2, 0, 0, 0, 0]);
  assert.equal(displays.length, spec.displayRows.length);
  for (const [index, tex] of displays.entries()) {
    const stacked = stackEquations(tex);
    if (!spec.displayRows[index]) assert.equal(stacked, tex);
    else assert.deepEqual(stacked.slice('\\begin{gathered}'.length, -'\\end{gathered}'.length).split('\\\\'),
      tex.trim().split(/\s*\\qquad\s+/));
  }
});

test('full orbit stacks both clocks and keeps the bound on physical time', () => {
  const {RESEARCH, stackEquations} = require('../scripts/gallery/research.cjs');
  const spec = RESEARCH['orbital-mechanics/FullOrbitNotebook.html'];
  assert.deepEqual(spec.displayRows, [3, 2, 3]);
  const source = readFileSync(spec.folder + '/FullOrbitNotebook.lean', 'utf8');
  const displays = Array.from(source.matchAll(/\$\$([\s\S]*?)\$\$/g), match => match[1]);
  assert.deepEqual(displays.map(tex => stackEquations(tex).split('\\\\').length), spec.displayRows);
});

test('stack the three stellar equations without changing the model', () => {
  const {RESEARCH, stackEquations} = require('../scripts/gallery/research.cjs');
  const model = String.raw`\theta'=r^{-2},\qquad r'=p,\qquad
p'=r^{-3}-(1-q)r^{-2}`;
  const stacked = String.raw`\begin{gathered}\theta'=r^{-2},\\r'=p,\\p'=r^{-3}-(1-q)r^{-2}\end{gathered}`;
  assert.equal(stackEquations(model), stacked);
  assert.equal(stackEquations(model.replace('\n', ' ')), stacked);
  assert.equal(RESEARCH['orbital-mechanics/StellarWindNotebook.html'].equations, 3);
});

test('the biochemical result links the exact source, research note and standalone project', () => {
  const {portableReader} = require('../scripts/gallery/research.cjs');
  const revision = 'a'.repeat(40);
  const html = 'biochemical/SAIFResources.html';
  const file = 'SAIFResources.lean';
  const source_url = `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/biochemical-systems/saif-resources/${file}`;
  const entry = {html, source_url, source_sha256: 'abc', claims: 6, snapshot: {file}};
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, [entry]));
  const dom = new JSDOM('<div class="app"></div><summary>Saved check · 6 proofs passed</summary><p>source SHA-256 abc</p>');
  try {
    const topic = index.window.document.querySelector('#biochemical');
    assert.equal(topic?.querySelector('h2').textContent, 'Biochemical systems');
    assert.equal(topic.querySelector('.notebook-title').getAttribute('href'), html);
    assert.ok(topic.querySelector('li p').textContent.includes('New binding sites'));
    addNotebookNavigation(dom.window.document, entry);
    const page = dom.serialize();
    const portable = portableReader(page, entry, revision);
    const note = 'https://notebooks.gimlelabs.com/discoveries/saif-resources/';
    assert.ok(portable.includes('href="' + note + '"'));
    assert.ok(portable.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/biochemical-systems/saif-resources">Lean project</a>`));
    assert.ok(portable.includes('href="' + source_url + '"'));
    assert.throws(() => portableReader(page, {...entry, source_url: source_url.replace('biochemical-systems/', 'research/')}, revision));
  } finally { index.window.close(); dom.window.close(); }
});

test('each biochemical notebook links to its own current Lean project', () => {
  const {portableReader, readerPages, RESEARCH} = require('../scripts/gallery/research.cjs');
  const revision = 'a'.repeat(40);
  const projects = [
    ['biochemical', 'SAIFResources', 'saif-resources', 5],
    ['missing-bit', 'MissingBitNotebook', 'missing-bit', 4],
    ['one-bit', 'OneBitNotebook', 'one-bit', 4],
    ['palmitate', 'PalmitateNotebook', 'palmitate', undefined],
    ['saif-binding', 'SAIFBindingNotebook', 'saif-binding', 5],
    ['saif-population', 'PopulationNotebook', 'saif-population', undefined],
    ['lipid-turnover', 'LipidTurnoverNotebook', 'lipid-turnover', undefined],
    ['the-overshoot', 'OvershootNotebook', 'the-overshoot', undefined],
  ];
  const entries = projects.map(([, stem, slug]) => ({
    html: 'biochemical/' + stem + '.html',
    source_url: `https://github.com/gimlelabs/glitnir-notebooks/blob/${revision}/research/biochemical-systems/${slug}/${stem}.lean`,
    snapshot: {file: stem + '.lean'},
    source_sha256: 'abc',
    claims: 2,
  }));
  const index = new JSDOM(galleryIndex({repository: 'gimlelabs/glitnir-notebooks', revision}, entries));
  try {
    const links = [...index.window.document.querySelectorAll('#biochemical li .notebook-title')];
    assert.deepEqual(links.map(a => a.getAttribute('href')).sort(), entries.map(e => e.html).sort());
    assert.match(links.find(a => a.getAttribute('href') === entries[1].html).closest('li').querySelector('h3').textContent, /missing bit/);
    assert.match(links.find(a => a.getAttribute('href') === entries[2].html).closest('li').querySelector('h3').textContent, /one noisy reading/);
    assert.match(links.find(a => a.getAttribute('href') === entries[3].html).closest('li').querySelector('h3').textContent, /palmitoyl-CoA/);
    assert.match(links.find(a => a.getAttribute('href') === entries[4].html).closest('li').querySelector('h3').textContent, /How much binding/);
    assert.match(links.find(a => a.getAttribute('href') === entries[5].html).closest('li').querySelector('h3').textContent, /One in eight/);
    assert.match(links.find(a => a.getAttribute('href') === entries[6].html).closest('li').querySelector('h3').textContent, /different turnover/);
    assert.match(links.find(a => a.getAttribute('href') === entries[7].html).closest('li').querySelector('h3').textContent, /without overshooting/);
  } finally { index.window.close(); }
  for (const [i, [folder, , slug, equations]] of projects.entries()) {
    const entry = entries[i];
    assert.deepEqual(readerPages(folder), [entry.html]);
    assert.equal(RESEARCH[entry.html].equations, equations);
    const dom = new JSDOM('<div class="app"></div><summary>Saved check · 2 proofs passed</summary><p>source SHA-256 abc</p>');
    try {
      addNotebookNavigation(dom.window.document, entry);
      const html = portableReader(dom.serialize(), entry, revision);
      const note = 'https://notebooks.gimlelabs.com/discoveries/' + slug + '/';
      const links = JSDOM.fragment(html).querySelectorAll('.gallery-nav a');
      assert.deepEqual([...links].map(a => a.href), [
        note, `https://github.com/gimlelabs/glitnir-notebooks/tree/main/research/biochemical-systems/${slug}`, entry.source_url,
      ]);
      assert.equal(links[1].textContent, 'Lean project');
      assert.equal(links[2].textContent, 'Lean file ↗');
    } finally { dom.window.close(); }
  }
});

test('stack the paired enzyme and metabolite bounds without changing either inequality', () => {
  const {stackBounds} = require('../scripts/gallery/research.cjs');
  const source = String.raw`E'\ge14.4-8.126E, \qquad M'\ge0.99 E-2.066 M.`;
  assert.equal(stackBounds(source), String.raw`\begin{gathered}E'\ge14.4-8.126E,\\M'\ge0.99 E-2.066 M.\end{gathered}`);
  assert.throws(() => stackBounds('a single expression'));
});

test('the controller difference wraps before its loss term without changing the equation', () => {
  const {stackDifference} = require('../scripts/gallery/research.cjs');
  const source = "(z_1-z_2)'=2-y-0.03(z_1-z_2).";
  const rows = stackDifference(source);
  assert.equal(rows, String.raw`\begin{aligned}(z_1-z_2)'&=2-y\\&{}-0.03(z_1-z_2).\end{aligned}`);
  assert.throws(() => stackDifference("d'=2-y"));
});

test('the equilibrium pair stacks at its TeX space even directly after a comma', () => {
  const {stackBounds} = require('../scripts/gallery/research.cjs');
  const source = String.raw`c=\frac{Ly}{y+1.2},\qquad u=y+\frac c5.`;
  assert.equal(stackBounds(source), String.raw`\begin{gathered}c=\frac{Ly}{y+1.2},\\u=y+\frac c5.\end{gathered}`);
});

test('model equations stack at both spaces and newlines after an alignment mark', () => {
  const {stackEquations} = require('../scripts/gallery/research.cjs');
  const model = String.raw`S'&=-gX, & X'&=(g-d)X,\\
E'&=v-(d_E+g)E, &
M'&=aE-(b+g)M-\frac{\ell M}{1+kM}.`;
  const stacked = String.raw`S'&=-gX,\\ X'&=(g-d)X,\\
E'&=v-(d_E+g)E,\\ M'&=aE-(b+g)M-\frac{\ell M}{1+kM}.`;
  assert.equal(stackEquations(model), stacked);
  assert.equal(stackEquations(model.replace('&\n', '& ')), stacked);
});

test('stack the five palmitoyl-CoA displays without changing any symbol', () => {
  const {stackSupply} = require('../scripts/gallery/research.cjs');
  const source = readFileSync(path.join(__dirname, '../research/biochemical-systems/palmitate/PalmitateNotebook.lean'), 'utf8');
  const displays = source.split('$$').filter((_, i) => i % 2);
  assert.equal(displays.length, 5);
  for (const [i, tex] of displays.entries()) {
    const rows = stackSupply(tex, i);
    const plain = rows.replace(/\\(?:begin|end)\{gathered\}|\\\\|\{\}|\s/g, '');
    assert.equal(plain, tex.replace(/\\qquad|\s/g, ''));
    assert.equal(rows.split('\\\\').length, [2, 3, 3, 3, 3][i]);
  }
  assert.throws(() => stackSupply('unknown expression', 2));
});

test('population and lipid displays keep every factor and comparison when stacked', () => {
  const {RESEARCH, stackEquations} = require('../scripts/gallery/research.cjs');
  for (const [stem, counts] of [['Population', [0, 5, 0]], ['LipidTurnover', [2, 0, 0, 3, 0]]]) {
    const {folder, displayRows} = RESEARCH['biochemical/' + stem + 'Notebook.html'];
    assert.deepEqual(displayRows, counts);
    const file = path.join(__dirname, '..', folder, stem + 'Notebook.lean');
    const displays = readFileSync(file, 'utf8').split('$$').filter((_, i) => i % 2);
    assert.equal(displays.length, counts.length);
    const symbols = tex => tex.replace(/\\(?:begin|end)\{gathered\}|\\qquad|\\\\|&|\s/g, '');
    for (const [i, tex] of displays.entries()) {
      const shown = stackEquations(tex);
      assert.equal(symbols(shown), symbols(tex));
      if (counts[i]) assert.equal(shown.split('\\\\').length, counts[i]);
    }
  }
});

test('the catalogue pairs every gallery route with its Lean file and project guide', () => {
  const {RESEARCH} = require('../scripts/gallery/research.cjs');
  const root = path.join(__dirname, '..');
  const readme = readFileSync(path.join(root, 'README.md'), 'utf8');
  const catalogue = readme.split('\n');
  const projects = {
    'examples/basics': ['examples/basics/Parity', 'examples/basics/Starter', 'examples/basics/InsertionSort'],
    'examples/linear-systems': ['examples/basics/ScalarDecay', 'examples/circuits/LinearCircuitFibonacci', 'examples/circuits/LinearCircuitJordan'],
  };
  function checkRow(route, source, project) {
    const rows = catalogue.filter(line => line.includes('(https://notebooks.gimlelabs.com/' + route + ')'));
    assert.equal(rows.length, 1, route);
    assert.ok(rows[0].includes('](' + source + ')'), source);
    assert.ok(readFileSync(path.join(root, source)).length);
    assert.ok(readFileSync(path.join(root, project, 'README.md')).length);
    const link = '](' + project + '/)';
    if (project === 'research/navier-stokes' || project.startsWith('examples/')) {
      assert.equal(readme.split(link).length - 1, 1, project);
      assert.ok(!rows[0].includes(link), route);
    } else {
      assert.ok(rows[0].includes(link), project);
    }
  }
  for (const [project, files] of Object.entries(projects)) {
    for (const file of files) checkRow(file.slice('examples/'.length) + '.html', project + '/' + file + '.lean', project);
  }
  for (const [route, {folder}] of Object.entries(RESEARCH)) {
    const project = folder || 'research/navier-stokes';
    const source = (folder || project + '/PeriodicFlow') + '/' + path.basename(route, '.html') + '.lean';
    checkRow(route, source, project);
  }
  for (const [name, stem] of [['eth', 'EthWalkthrough'], ['3sum-apsp', 'ThreeSumApspWalkthrough']]) {
    const source = 'walkthroughs/' + name + '/' + stem;
    assert.ok(catalogue.some(line => line.includes('(https://notebooks.gimlelabs.com/' + source + '.html)') &&
      line.includes('](' + source + '.lean)') && line.includes('](https://notebooks.gimlelabs.com/' + path.dirname(source) + '/map.html)')));
  }
});

test('saved readers pair current project folders with immutable Lean file links', () => {
  const {RESEARCH} = require('../scripts/gallery/research.cjs');
  for (const [route, {folder}] of Object.entries(RESEARCH)) {
    const project = folder || 'research/navier-stokes';
    const file = path.basename(route);
    const reader = readFileSync(path.join(__dirname, '..', project, 'html', file), 'utf8');
    assert.ok(reader.includes(`href="https://github.com/gimlelabs/glitnir-notebooks/tree/main/${project}">Lean project</a>`), route);
    assert.ok(reader.includes(`href="https://notebooks.gimlelabs.com/discoveries/${RESEARCH[route].slug}/"`), route);
    const pinned = reader.match(/github\.com\/gimlelabs\/glitnir-notebooks\/blob\/[0-9a-f]{40}\/[^"]+\.lean"/);
    assert.ok(pinned?.[0].endsWith('/' + file.replace('.html', '.lean"')), route);
  }
});

test('each discovery links to its story, notebook and pinned source in both directions', () => {
  const {RESEARCH} = require('../scripts/gallery/research.cjs');
  const entries = Object.keys(RESEARCH).map(html => ({html}));
  const index = new JSDOM(galleryIndex({repository: 'owner/examples', revision: 'abc'}, entries));
  const doc = index.window.document;
  assert.equal(doc.querySelectorAll('#discoveries li').length, 21);
  assert.equal(doc.querySelectorAll('#discoveries .topic').length, 6);
  for (const {html} of entries) {
    const url = 'discoveries/' + RESEARCH[html].slug + '/index.html';
    const item = doc.querySelector('li a[href="' + html + '"]').closest('li');
    assert.ok(item.querySelector('a[href="' + url + '"]'));
    const book = new JSDOM('<div class="app"></div>');
    addNotebookNavigation(book.window.document, {html, source_url: 'https://github.com/example', snapshot: {file: 'A.lean'}});
    const back = book.window.document.querySelector('.gallery-back');
    assert.equal(back.getAttribute('href'), '../' + url);
    assert.match(back.textContent, /Back to discovery/);
    assert.ok(book.window.document.querySelector('#public-nav'));
    assert.equal(book.window.document.querySelector('.gallery-source').href, 'https://github.com/example');
    book.window.close();
  }
  index.window.close();
});
