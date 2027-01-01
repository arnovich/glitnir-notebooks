// Open the complete site in a real browser with scripts disabled and no network.
const assert = require('node:assert/strict');
const fs = require('node:fs/promises');
const path = require('node:path');
const {pathToFileURL} = require('node:url');
const {chromium} = require('playwright');
const {RESEARCH} = require('./research.cjs');

// A walkthrough's map is the helper's page, published as drawn: it runs a script
// and loads KaTeX from cdnjs with Subresource Integrity. Load it
// with scripts on and the network blocked, show one statement, and fail on any
// script error or on a request to anything but that KaTeX.
const MAP_KATEX = /^https:\/\/cdnjs\.cloudflare\.com\/ajax\/libs\/KaTeX\/0\.16\.9\//;
async function checkMap(browser, file) {
  const context = await browser.newContext({colorScheme: 'dark', viewport: {width: 1100, height: 760}});
  const requests = [];
  const errors = [];
  await context.route(/^https?:/, route => { requests.push(route.request().url()); return route.abort(); });
  try {
    const page = await context.newPage();
    page.on('pageerror', error => errors.push(error));
    await page.goto(pathToFileURL(file).href);
    assert.equal(await page.locator('body').evaluate(node => getComputedStyle(node).backgroundColor), 'rgb(246, 247, 249)', `Map must stay light: ${file}`);
    const box = page.locator('#map [data-id]').first();
    const id = await box.getAttribute('data-id');
    await box.click();
    const data = JSON.parse(await page.locator('#walkthrough-data').textContent());
    assert.equal(await page.locator('#detail h1').textContent(), data.nodes.find(node => node.id === id).label, `Map does not show a statement: ${file}`);
    await page.setViewportSize({width: 390, height: 844});
    const before = await page.locator('#map svg').evaluate(svg => svg.clientWidth);
    await page.locator('#plus').click();
    assert.ok(await page.locator('#map svg').evaluate(svg => svg.clientWidth) > before);
    await page.locator('#choose').selectOption(data.nodes[1].id);
    assert.equal(await page.locator('#detail h1').innerText(), data.nodes[1].label);
    const current = page.locator('#map [aria-pressed="true"][tabindex="0"]');
    await current.press('ArrowLeft');
    assert.equal(await current.getAttribute('data-id'), data.nodes[0].id);
    await page.locator('#fit').click();
    assert.ok(await page.locator('#map').evaluate(map => map.scrollWidth <= map.clientWidth + 1));
    assert.deepEqual(errors, [], `Script error in ${file}`);
    assert.deepEqual(requests.filter(url => !MAP_KATEX.test(url)), [], `Map requests more than KaTeX: ${file}`);
  } finally { await context.close(); }
}

async function checkInsertionDerivation(page, url) {
  for (const width of [1100, 390, 320]) {
    await page.setViewportSize({width, height: 760});
    await page.goto(url);
    const section = page.locator('#insertion-sort-derivation');
    const nativeTabs = await page.locator('#derivation-tab').count() > 0;
    assert.equal(await section.evaluate(node => node.open), nativeTabs);
    await page.getByRole('link', {name: 'Derivation', exact: true}).click();
    assert.equal(new URL(page.url()).hash, '#insertion-sort-derivation');
    if (nativeTabs) {
      await section.getByRole('link', {name: 'Read insert_sorted in Notebook'}).click();
      assert.ok(await page.locator(':target .claim').isVisible());
      await page.getByRole('link', {name: 'Derivation', exact: true}).click();
    } else {
      await section.locator(':scope > summary').press('Enter');
    }
    assert.ok(await section.getByText('Empty list', {exact: true}).isVisible());
    await section.getByText('Nonempty list', {exact: true}).press('Enter');

    const comparison = section.locator('.derivation-step').filter({hasText: 'by_cases hxy : x ≤ y'});
    await comparison.locator('summary').press('Enter');
    assert.match(await comparison.innerText(), /Goals before[\s\S]*Goals after[\s\S]*hxy : x ≤ y[\s\S]*hxy : ¬x ≤ y/);
    await section.getByText('Insert before the head (x ≤ y)', {exact: true}).press('Enter');
    assert.ok(await section.getByText('Show that x is a lower bound', {exact: true}).isVisible());
    await section.getByText('Insert into the tail (¬ (x ≤ y))', {exact: true}).press('Enter');
    assert.ok(await section.getByText('The new tail stays ordered', {exact: true}).isVisible());
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));

    const link = comparison.getByRole('link', {name: 'View Lean line 54', exact: true});
    await link.click();
    assert.equal(new URL(page.url()).hash, '#source-L54');
    const sourceLine = page.locator('#source-L54');
    assert.ok(await sourceLine.isVisible(), 'The source link must reveal the Lean line');
    assert.match(await sourceLine.innerText(), /by_cases hxy : x ≤ y/);
  }
  await page.setViewportSize({width: 1100, height: 760});
  console.log('Browser checked insertion sort Derivation at desktop and mobile widths');
}

async function checkInsertionClaimGraph(page, url) {
  const targets = [
    'insert_preserves_bound', 'insert_sorted', 'insertion_sort_sorted',
    'insert_perm', 'insertion_sort_perm', 'insertion_sort_correct',
  ].map(name => `#cell-InsertionSort.${name}`).sort();
  for (const width of [1100, 800, 390, 320]) {
    await page.setViewportSize({width, height: 760});
    await page.goto(url);
    const graph = page.locator('#claim-graph');
    const diagram = width > (await graph.locator('.export-dependencies').count() ? 850 : 740);
    await page.getByRole('link', {name: 'Claim graph', exact: true}).press('Enter');
    assert.equal(new URL(page.url()).hash, '#claim-graph');
    assert.equal(await graph.locator('svg').isVisible(), diagram);
    assert.equal(await graph.locator('.proof-edge').count(), 5);
    assert.equal(await graph.locator('.claim-graph-uses a, .export-dependencies li div a').count(), 5);
    const selector = diagram ? 'svg a' : ':is(.claim-graph-list,.export-dependencies) li > a';
    const links = await graph.locator(selector).evaluateAll(anchors =>
      anchors.map(anchor => anchor.getAttribute('href')).sort());
    assert.deepEqual(links, targets);
    for (const target of targets) {
      const link = graph.locator(`${selector}[href="${target}"]`);
      await link.press('Enter');
      assert.equal(new URL(page.url()).hash, target);
      assert.equal(await page.evaluate(() => document.activeElement?.id), target.slice(1));
      assert.ok(await page.locator(':target .claim').isVisible());
      await page.goBack();
    }
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  }
  await page.setViewportSize({width: 1100, height: 760});
  console.log('Browser checked insertion sort Claim graph at desktop and mobile widths');
}

async function checkReader(page, entry) {
  const count = {
    'MissingBitNotebook.html': 4,
    'OneBitNotebook.html': 8,
    'PalmitateNotebook.html': 13,
    'SAIFBindingNotebook.html': 15,
    'PopulationNotebook.html': 13,
    'LipidTurnoverNotebook.html': 14,
    'ThreeWavesNotebook.html': 2,
    'UnequalNotebook.html': 5,
    'SilentMoveNotebook.html': 14,
    'SwitchNotebook.html': 7,
    'GridNotebook.html': 7,
    'OvershootNotebook.html': 6,
    'SaltNotebook.html': 9,
    'FirstExitNotebook.html': 11,
    'FullOrbitNotebook.html': 8,
    'StellarWindNotebook.html': 8,
    'OctaveStaircaseNotebook.html': 4,
    'CrowdedTransfersNotebook.html': 2,
  };
  assert.equal(await page.locator('#reader-style').count(), 1);
  assert.equal(await page.locator('.gallery-nav a[href="' + entry.source_url + '"]').count(), 1);
  const label = await page.locator('.heading details:has(.snapshot) summary').innerText();
  if (entry.walkthrough) assert.equal(label, 'Unchecked walkthrough');
  else if (entry.html === 'basics/ScalarDecay.html') assert.equal(label, 'Saved results · Includes an unfinished claim');
  else assert.equal(label, `Saved check · ${entry.claims} proofs passed`);
  assert.equal(await page.locator('.claim-statement .signature').count(), count[path.basename(entry.html)] || 0);
  if (entry.html === 'biochemical/MissingBitNotebook.html') {
    assert.equal(await page.locator('.statement-expansion .signature').count(), 1);
  }
  if (entry.html === 'biochemical/OneBitNotebook.html') {
    assert.equal(await page.locator('.statement-expansion .signature').count(), 3);
  }
  assert.equal(await page.locator('.project-claim article.claim').count(), entry.claims);
  if (entry.html === 'control-theory/UnequalNotebook.html') {
    assert.equal(await page.locator('.prose a[href="https://arxiv.org/pdf/2202.06960"]').count(), 1);
  }
  const project = RESEARCH[entry.html];
  for (const width of [1100, 860, 820, 390, 320]) {
    await page.setViewportSize({width, height: 760});
    if (project?.equations || project?.displayRows) {
      const displays = page.locator('.math-display');
      const counts = project.displayRows || [project.equations];
      if (project.displayRows) assert.equal(await displays.count(), counts.length);
      for (const [index, count] of counts.entries()) {
        const model = displays.nth(index);
        assert.equal(await model.locator('mtr').count(), count, 'Show one model equation per row');
        assert.ok(await model.evaluate(node => node.scrollWidth <= node.clientWidth + 1),
          `Model display ${index + 1} must fit at ${width}px`);
      }
    }
    if (entry.html.startsWith('control-theory/') || entry.html.startsWith('stochastic-systems/')) {
      assert.ok(await page.locator('.math-display').evaluateAll(nodes =>
        nodes.every(node => node.scrollWidth <= node.clientWidth + 1)), entry.html + ' equations fit at ' + width);
    }
    if (entry.html === 'biochemical/SAIFBindingNotebook.html') {
      const displays = page.locator('.math-display');
      assert.equal(await displays.count(), 3);
      assert.equal(await displays.nth(1).locator('mtr').count(), 2);
      assert.equal(await displays.nth(2).locator('mtr').count(), 2);
      assert.ok(await displays.evaluateAll(nodes => nodes.every(node =>
        node.scrollWidth <= node.clientWidth + 1)), 'Clipped binding formula at ' + width + 'px');
    }
    if (project?.supplyBounds) {
      const displays = page.locator('.math-display');
      assert.equal(await displays.count(), 5);
      assert.equal(await page.locator('main a[href^="https://doi.org/"]').count(), 2);
      assert.ok(await displays.evaluateAll(nodes => nodes.every(node =>
        node.scrollWidth <= node.clientWidth + 1)), 'Clipped donor inequality at ' + width + 'px');
    }
    if (project?.pairedBounds) {
      const displays = page.locator('.math-display');
      assert.equal(await displays.nth(1).locator('mtr').count(), 2);
      assert.equal(await displays.count(), 3);
      if (width === 320) {
        const gapSize = await displays.last().evaluate(node => parseFloat(getComputedStyle(node).fontSize));
        assert.ok(gapSize >= 16 && gapSize <= 19, 'Keep the gap inequality readable with room for font differences');
      }
      assert.ok(await displays.evaluateAll(nodes => nodes.every(node =>
        node.scrollWidth <= node.clientWidth + 1)), `Clipped comparison at ${width}px`);
    }
    const contents = page.locator('.jump > summary:visible, .export-layout > .export-outline:visible');
    assert.equal(await contents.count(), 1, `Missing or duplicate contents at ${width}px`);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    assert.ok(await page.evaluate(() => {
      const right = selector => document.querySelector(selector).getBoundingClientRect().right;
      return right('.export-layout .doc-inner') <= right('.app') + 1;
    }), `Clipped notebook at ${width}px`);
    assert.ok(await page.locator('.signature, .uses > *').evaluateAll(nodes =>
      nodes.every(node => node.scrollWidth <= node.clientWidth + 1)), 'Clipped Lean statement or dependency');
  }
  await page.locator('#claim-graph-tab').click();
  assert.ok(await page.locator('#claim-graph').isVisible(), 'Missing claim graph');
  assert.ok(await page.locator('.graph-observation-note').evaluateAll(nodes =>
    nodes.every(node => node.scrollWidth <= node.clientWidth + 1)), 'Clipped claim graph dependency');
  await page.locator('#source-tab').click();
  assert.ok(await page.locator('#source-view').isVisible(), 'Missing Lean source');
  if (project?.folder) {
    const file = path.basename(entry.html, '.html') + '.lean';
    const source = await fs.readFile(path.join(__dirname, '../..', project.folder, file), 'utf8');
    // Glitnir renders an empty source line as a single space.
    const lines = await page.locator('#source-view table tr td:last-child').allTextContents();
    assert.deepEqual(lines, source.trimEnd().split('\n').map(line => line || ' '), file);
  }
  await page.locator('#document-tab').click();
  await page.setViewportSize({width: 1100, height: 760});
}

// Exercise the enhanced index separately so the offline, script-free reader
// checks above still cover every exported notebook.
async function checkCollections(browser, root, entries) {
  const page = await browser.newPage();
  const errors = [];
  page.on('pageerror', error => errors.push(error.message));
  page.on('requestfailed', request => errors.push(request.url()));
  await page.route(/^https?:/, route => route.abort());
  const index = pathToFileURL(path.join(root, 'index.html')).href;
  const stories = entries.filter(entry => RESEARCH[entry.html]);
  const guides = entries.filter(entry => entry.walkthrough);
  const examples = entries.length - stories.length - guides.length;
  for (const width of [1100, 390, 320]) {
    await page.setViewportSize({width, height: 850});
    await page.goto(index);
    for (const [name, count] of [['discoveries', stories.length], ['examples', examples], ['walkthroughs', guides.length]]) {
      if (!count) continue;
      await page.locator(`.tabs a[href="#${name}"]`).click();
      assert.equal(await page.locator('.notebook-title:visible').count(), count, name);
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), name);
      if (name === 'walkthroughs') continue;
      const options = await page.locator('#subject option').evaluateAll(nodes => nodes.map(node => node.value));
      for (const [i, topic] of options.entries()) {
        if (width > 720) await page.locator('.filters button').nth(i).click();
        else await page.locator('#subject').selectOption({index: i});
        const labels = await page.locator('li:visible small').allTextContents();
        assert.ok(labels.length && labels.every(label => !topic || label === topic), topic);
      }
    }
  }
  for (const entry of stories) {
    const {slug} = RESEARCH[entry.html];
    const url = pathToFileURL(path.join(root, 'discoveries', slug, 'index.html')).href;
    await page.goto(url);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), slug);
    assert.equal(await page.locator('.katex-error').count(), 0);
    assert.equal(await page.locator('meta[name="description"]').getAttribute('content'),
      await page.locator('h1 + p').textContent(), slug);
    const book = pathToFileURL(path.join(root, entry.html)).href;
    assert.equal(await page.locator('.notebook-link').evaluate(a => a.href), book);
    await page.locator('.notebook-link').click();
    assert.equal(await page.locator('.gallery-back').evaluate(a => a.href), url);
    assert.equal(await page.locator('.gallery-source').evaluate(a => a.href), entry.source_url);
  }
  assert.deepEqual(errors, []);
  await page.close();
}

async function main() {
  const root = path.resolve(process.argv[2] || '_site');
  const manifest = JSON.parse(await fs.readFile(path.join(root, 'manifest.json'), 'utf8'));
  const browser = await chromium.launch({executablePath: process.env.GALLERY_CHROMIUM_EXECUTABLE || undefined});
  const context = await browser.newContext({javaScriptEnabled: false, colorScheme: 'dark', viewport: {width: 1100, height: 760}, deviceScaleFactor: 1});
  const network = [];
  await context.route(/^https?:/, route => { network.push(route.request().url()); return route.abort(); });
  const page = await context.newPage();
  await fs.mkdir(path.join(root, 'previews'), {recursive: true});
  try {
    for (const entry of manifest.notebooks) {
      await page.goto(pathToFileURL(path.join(root, entry.html)).href);
      assert.equal(await page.locator('h1').first().textContent(), entry.title);
      assert.equal(await page.locator('.app').evaluate(node => getComputedStyle(node).backgroundColor), 'rgb(255, 255, 255)', `Export must stay light with a dark system theme: ${entry.html}`);
      assert.equal(await page.locator('.view-cell').count(), entry.diagrams);
      const drawn = await page.locator('.view-cell').evaluateAll(views => views.filter(view => view.querySelector('svg.circuit-scene, .view-body img')).length);
      assert.equal(drawn, entry.diagrams - (entry.unavailable_diagrams || 0), `Undrawn diagrams: ${entry.html}`);
      assert.equal(await page.locator('.claim').count(), entry.claims);
      assert.equal(await page.locator('.katex-error,.view-wait,script').count(), 0);
      const details = page.locator('.heading details:has(.snapshot)');
      if (await details.count()) {
        if (entry.walkthrough) assert.equal(await details.locator('summary').innerText(), 'Unchecked walkthrough');
        await details.locator('summary').click();
      }
      assert.ok((await page.locator('.snapshot').innerText()).includes(entry.source_sha256));
      if (entry.walkthrough) {
        // Unchecked: the page says so and links its clickable map, published beside it.
        assert.ok((await page.locator('.snapshot').innerText()).includes(entry.unchecked_notice), `Walkthrough not shown as unchecked: ${entry.html}`);
        await checkMap(browser, path.join(root, entry.walkthrough.map));
      }
      if (await details.count()) await details.locator('summary').click();
      const imagesOK = await page.locator('img').evaluateAll(images => images.every(image => image.complete && image.naturalWidth > 0));
      assert.ok(imagesOK, `Unloaded images: ${entry.html}`);
      for (const href of await page.locator('a[href]').evaluateAll(links => links.map(link => link.getAttribute('href')))) {
        if (!/^(https?:|mailto:|#)/.test(href)) await fs.access(path.resolve(root, path.dirname(entry.html), href.split('#')[0]));
      }
      if (['circuits/LinearCircuitFibonacci.html', 'circuits/LinearCircuitJordan.html'].includes(entry.html)) {
        await page.screenshot({path: path.join(root, 'previews', path.basename(entry.html, '.html') + '.png')});
      }
      await checkReader(page, entry);
      if (entry.html === 'basics/InsertionSort.html') {
        const insertionSort = pathToFileURL(path.join(root, entry.html)).href;
        await checkInsertionDerivation(page, insertionSort);
        await checkInsertionClaimGraph(page, insertionSort);
      }
      console.log(`Browser checked ${entry.html}`);
    }
    for (const width of [1100, 390, 320]) {
      await page.setViewportSize({width, height: 850});
      await page.goto(pathToFileURL(path.join(root, 'index.html')).href);
      assert.equal(await page.locator('.notebook-title').count(), manifest.notebooks.length);
      const galleryImagesOK = await page.locator('img').evaluateAll(images => images.every(image => image.complete && image.naturalWidth > 0));
      assert.ok(galleryImagesOK, 'Gallery image failed to load');
      const fontsOK = await page.evaluate(async () => {
        await document.fonts.ready;
        return ['400 17px Inter', '500 17px Inter'].every(font => document.fonts.check(font));
      });
      assert.ok(fontsOK, 'Gallery fonts failed to load');
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), 'Gallery overflows viewport');
      for (const href of await page.locator('a[href]').evaluateAll(links => links.map(link => link.getAttribute('href')))) {
        if (!/^(https?:|#)/.test(href)) await fs.access(path.join(root, href.split('#')[0]));
      }
      if (process.env.GALLERY_QA_DIRECTORY) {
        await fs.mkdir(process.env.GALLERY_QA_DIRECTORY, {recursive: true});
        await page.screenshot({path: path.join(process.env.GALLERY_QA_DIRECTORY, `gallery-${width}.png`), fullPage: true});
      }
    }
    assert.deepEqual(network, [], 'Exports must be readable offline');
    await checkCollections(browser, root, manifest.notebooks);
  } finally { await browser.close(); }
}

module.exports = {checkInsertionClaimGraph};
if (require.main === module) main().catch(error => { console.error(error); process.exitCode = 1; });
