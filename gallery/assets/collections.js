// Start with a readable, grouped catalogue even when scripts are disabled.
const tabs = [...document.querySelectorAll('.tabs a')];
const collections = document.querySelector('.collections');
const aside = document.querySelector('aside');
const select = aside.querySelector('select');
const filters = aside.querySelector('.filters');
const title = document.querySelector('.hero h1');
const intro = document.querySelector('.hero p');
const anchors = new Map();
const descriptions = {
  discoveries: intro.textContent,
  examples: 'Learn how Glitnir notebooks work with short proofs and examples from linear systems.',
  walkthroughs: 'Explore the structure of two arguments and follow their steps in a proof map.',
};

function showCollection() {
  const [hash, query] = location.hash.split('?');
  const anchor = anchors.get(hash);
  const tab = tabs.find(link => link.hash === (anchor?.collection || hash)) || tabs[0];
  const params = new URLSearchParams(query);
  const name = tab.hash.slice(1);
  const active = document.getElementById(name);
  for (const link of tabs) {
    if (link === tab) link.setAttribute('aria-current', 'page');
    else link.removeAttribute('aria-current');
  }
  title.firstChild.textContent = tab.textContent;
  intro.textContent = descriptions[name];
  document.title = tab.textContent + ' — Gimle';
  for (const group of collections.children) group.hidden = group !== active;
  aside.hidden = name === 'walkthroughs';
  if (aside.hidden) return;
  const items = [...active.querySelectorAll('li')];
  const topics = [...new Set(items.map(item => item.dataset.topic))].sort();
  const requested = anchor?.topic || params.get('topic');
  const topic = topics.includes(requested) ? requested : '';
  filters.replaceChildren();
  select.replaceChildren();
  for (const subject of ['', ...topics]) {
    const count = items.filter(item => !subject || item.dataset.topic === subject).length;
    const button = document.createElement('button');
    button.value = subject;
    button.textContent = subject || 'All ' + name;
    const total = document.createElement('span');
    total.textContent = count;
    button.append(total);
    button.setAttribute('aria-pressed', subject === topic);
    filters.append(button);
    select.add(new Option((subject || 'All topics') + ' (' + count + ')', subject));
  }
  select.value = topic;
  for (const item of items) item.hidden = !!topic && topic !== item.dataset.topic;
}

function filter(topic) {
  const tab = tabs.find(link => link.hasAttribute('aria-current'));
  const query = topic ? '?' + new URLSearchParams({topic}) : '';
  history.replaceState(null, '', tab.hash + query);
  showCollection();
  if (aside.parentElement.getBoundingClientRect().top < 0) aside.parentElement.scrollIntoView();
}

for (const group of collections.querySelectorAll(':scope > div')) {
  for (const section of group.querySelectorAll('.topic')) {
    anchors.set('#' + section.id, {collection: '#' + group.id, topic: section.querySelector('h2').textContent});
  }
  const list = document.createElement('ul');
  list.setAttribute('role', 'list');
  for (const item of group.querySelectorAll('li')) {
    const label = document.createElement('small');
    label.textContent = item.closest('.topic').querySelector('h2').textContent;
    item.dataset.topic = label.textContent;
    item.prepend(label);
  }
  const items = [...group.querySelectorAll('li')];
  items.sort((a, b) => Number(a.dataset.order || 0) - Number(b.dataset.order || 0));
  list.append(...items);
  group.replaceChildren(list);
}

filters.addEventListener('click', event => {
  const button = event.target.closest('button');
  if (!button) return;
  const index = [...filters.children].indexOf(button);
  filter(button.value);
  filters.children[index].focus({preventScroll: true});
});
select.addEventListener('change', () => filter(select.value));
for (const tab of tabs) {
  tab.addEventListener('click', event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    history.pushState(null, '', tab.hash);
    showCollection();
  });
}
document.querySelector('.skip').addEventListener('click', event => {
  event.preventDefault();
  document.querySelector('main').focus();
});
window.addEventListener('popstate', showCollection);
showCollection();
