// Publish only stories with a matching exported proof.
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const fs = require('node:fs/promises');
const path = require('node:path');
const katex = require('katex');

const gallery = path.resolve(__dirname, '../../gallery');
const stories = require('../../gallery/stories.json');
const header = readFileSync(path.join(gallery, 'navigation.html'), 'utf8');

function navigation(index, embedded = false) {
  const prefix = path.posix.dirname(index) + '/';
  const assets = embedded ? 'assets/' : prefix === './' ? 'assets/' : prefix + 'assets/';
  return header.replaceAll('href="index.html"', `href="${index}"`)
    .replaceAll(/src="assets\/([\w.-]+)"/g, (_, file) => {
      if (!embedded) return `src="${assets}${file}"`;
      // Notebook exports must work without scripts or external images.
      const type = file.endsWith('.svg') ? 'svg+xml' : 'webp';
      const data = readFileSync(path.join(gallery, 'assets', file)).toString('base64');
      return `src="data:image/${type};base64,${data}"`;
    });
}

function math(body) {
  return body.replace(/\\\(([\s\S]*?)\\\)|\\\[([\s\S]*?)\\\]/g, (_, inline, display) =>
    katex.renderToString((display ?? inline).replaceAll('&amp;', '&'), {
      displayMode: display !== undefined, strict: 'error', throwOnError: true,
    }));
}

async function writeStories(output, entries, research, topics) {
  const root = path.join(output, 'discoveries');
  const source = path.join(gallery, 'stories');
  await fs.cp(path.join(source, 'assets'), path.join(root, 'assets'), {recursive: true});
  const dist = path.dirname(require.resolve('katex'));
  await fs.cp(path.join(dist, 'fonts'), path.join(root, 'assets/fonts'), {recursive: true});
  await fs.copyFile(path.join(dist, 'katex.min.css'), path.join(root, 'assets/katex.min.css'));
  await fs.copyFile(path.join(dist, '../LICENSE'), path.join(root, 'assets/LICENSE-KaTeX'));
  assert.deepEqual(new Set(Object.values(research).map(r => r.slug)),
    new Set(Object.keys(stories)), 'Every story needs a notebook');
  for (const {html} of entries) {
    const slug = research[html]?.slug;
    if (!slug) continue;
    const {title, description, pdf, pages, proof} = stories[slug];
    const subject = topics[html.split('/')[0]];
    const body = await fs.readFile(path.join(source, slug, 'body.html'), 'utf8');
    const page = `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${title} — Discoveries — Gimle</title>
  <meta name="description" content="${description}">
  <link rel="canonical" href="https://notebooks.gimlelabs.com/discoveries/${slug}/">
  <link rel="stylesheet" href="../assets/story.css">
  <link rel="stylesheet" href="../assets/katex.min.css">
  <link rel="stylesheet" href="../../assets/public-nav.css">
  <script defer src="../../assets/public-nav.js"></script>
  <script defer src="../assets/equations.js"></script>
</head>
<body class="research">
  ${navigation('../../index.html')}
  <main>
    <article class="research-note">
      <header>
        <a class="article-back" href="../../index.html">← Discoveries</a>
        <h1>${title}</h1>
        <p>${description}</p>
        <div class="article-actions">
          <a class="notebook-link" href="../../${html}">Open notebook →</a>
          <a href="${pdf}">PDF · ${pages} pages</a>
          <a href="${proof}">Lean project on GitHub</a>
        </div>
      </header>
      <div class="brief">
        <div class="byline"><span>${subject}</span><span>Gimle Labs</span></div>
        ${math(body)}
        <footer>
          <h2>Check the proof</h2>
          <p>The Glitnir notebook shows the argument alongside the Lean source and saved check results. The project README explains how to check the proofs with Lean 4.36 and Mathlib.</p>
          <div class="text-links"><a href="../../${html}">Open notebook →</a> <a href="${proof}">Lean project on GitHub</a></div>
          <p>This research note has not been peer reviewed.</p>
          <a class="article-back" href="../../index.html">← All discoveries</a>
        </footer>
      </div>
    </article>
  </main>
</body>
</html>`;
    await fs.mkdir(path.join(root, slug), {recursive: true});
    await fs.copyFile(path.join(source, slug, pdf), path.join(root, slug, pdf));
    await fs.writeFile(path.join(root, slug, 'index.html'), page);
  }
}

module.exports = {navigation, stories, writeStories};
