/**
 * Readable result cards: the whole paper as a map or a list to choose from, the proof figure of the
 * chosen result, and the cards of all results.
 *
 * The list holds every result once, in the page itself, so searching, printing and pages without
 * JavaScript cover the whole paper. The script builds the figure from copies of those cards.
 *
 * The design follows the proof figures of Vineeth S. Varma
 * (https://vineethsvarma.github.io/simulators/proof-figures/).
 *
 * A card is plain data and does not depend on the format of `paper.json`:
 *   { id, anchor, label, status, statusLabel, statementHtml, alert, findings: [{ href, label, title }],
 *     lean: { name, title, statement, url, place } | null, restsOn: [id], usedBy: [id] }
 * A foundation is { id, label, url, blueprintUrl, summaryHtml }. `restsOn` may name either.
 */

import { lanePath, orderRows } from './lanes.mjs'

const esc = s => String(s ?? '')
  .replaceAll('&', '&amp;')
  .replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;')
  .replaceAll('"', '&quot;')
  .replaceAll("'", '&#39;')

/** Cards side by side in a figure of this width or more, and in a narrower one. */
const ROWS = { width: 860, wide: 3, narrow: 2 }

/** Label size in the map, and the smallest size on screen that is still easy to read, in pixels. */
const MAP_LABEL = 13
const MIN_LABEL = 8.5

function renderCard(card, byId, foundationById) {
  const link = id => {
    const to = byId.get(id)
    if (to) return `<a class="pc-link" href="#${esc(to.anchor)}" data-proof="${esc(id)}" data-to="${esc(id)}">${esc(to.label)}</a>`
    const lib = foundationById.get(id)
    return `<a class="pc-link pc-link-lib" data-to="${esc(id)}" href="${esc(lib.url)}" target="_blank" rel="noopener">${esc(lib.label)}</a>`
  }
  const links = (ids, text, cls) => ids.length
    ? `<p class="pc-links ${cls}"><span>${text}</span> ${ids.map(link).join(' ')}</p>` : ''
  const { lean } = card
  const source = lean?.url ? `<a class="pc-source" href="${esc(lean.url)}" target="_blank" rel="noopener">${esc(lean.place || 'Source')} ↗</a>` : ''
  const leanHtml = !lean ? '' : lean.statement
    ? `<details class="pc-lean"><summary>Lean: <code title="${esc(lean.title)}">${esc(lean.name)}</code></summary><pre tabindex="0"><code>${esc(lean.statement)}</code></pre>${source}</details>`
    : `<p class="pc-lean">Lean: <code title="${esc(lean.title)}">${esc(lean.name)}</code> ${source}</p>`
  const parts = [
    `<header><h3>${esc(card.label)}</h3><span class="pill pill-${esc(card.status)}">${esc(card.statusLabel)}</span></header>`,
    `<div class="pc-statement">${card.statementHtml}</div>`,
    card.alert && `<p class="pc-alert"><strong>${esc(card.alert)}</strong></p>`,
    ...card.findings.map(f => `<p class="pc-finding"><strong>${esc(f.label)}:</strong> <a href="${esc(f.href)}">${esc(f.title)}</a></p>`),
    links(card.restsOn, 'Rests on', 'pc-rests'),
    links(card.usedBy, 'Used by', 'pc-used'),
    leanHtml,
  ].filter(Boolean)
  return `<article class="pc-card pc-${esc(card.status)}" id="${esc(card.anchor)}" data-card="${esc(card.id)}" data-rests="${esc(JSON.stringify(card.restsOn))}">
        ${parts.join('\n        ')}
      </article>`
}

/**
 * The whole paper to choose from, and the proof figure, which `CARDS_JS` fills in. In `mapSvg` every
 * node has a `data-node-id`: the id of its card or foundation.
 */
export function renderProofFigure(cards, foundations, { mapSvg, legendHtml = '', mapHref = '' }) {
  const hasLean = cards.some(c => c.lean?.statement)
  return `<section id="whole-paper">
      <h2>The paper and its proofs</h2>
      <p class="pc-note">Choose a result to see what its proof rests on. The maths is written by people${hasLean ? ', and Lean prints the Lean statements' : ''}.</p>
      <div class="pc-pick">
        <div class="pc-pick-bar">
          <span class="pc-views" role="group" aria-label="Show the paper as" hidden><button type="button" data-view="map">Map</button><button type="button" data-view="list">List</button></span>
          <span class="pc-legend">${legendHtml}</span>
          ${mapHref ? `<a class="top-btn" id="pc-map" href="${esc(mapHref)}">Full-screen map</a>` : ''}
        </div>
        <div class="pc-map">${mapSvg}</div>
        <ul hidden>${cards.map(c => `<li><a href="#${esc(c.anchor)}" data-proof="${esc(c.id)}"><span>${esc(c.label)}</span>${c.status === 'proved' ? '' : `<span class="pill pill-${esc(c.status)}">${esc(c.statusLabel)}</span>`}</a></li>`).join('')}</ul>
      </div>
      <div class="pc-proof" id="pc-proof" role="region" aria-labelledby="pc-title" hidden>
        <div class="pc-bar">
          <h3 id="pc-title" tabindex="-1"></h3>
          <button type="button" class="top-btn" id="pc-close">Close ✕</button>
        </div>
        <div class="pc-tools">
          <button type="button" class="top-btn" id="pc-more" hidden></button>
          <button type="button" class="top-btn" id="pc-unfold" aria-pressed="false"${hasLean ? '' : ' hidden'}>Show Lean</button>
        </div>
        <div class="pc-figure" id="pc-figure"></div>
      </div>
      <template id="pc-foundations">${foundations.map(f => `<div class="pc-card pc-foundation" data-card="${esc(f.id)}" data-rests="[]">
        <header><strong>${esc(f.label)}</strong><span><a href="${esc(f.url)}" target="_blank" rel="noopener">Docs ↗</a>${f.blueprintUrl ? ` <a href="${esc(f.blueprintUrl)}" target="_blank" rel="noopener">Blueprint ↗</a>` : ''}</span></header>
        <div class="pc-statement">${f.summaryHtml}</div>
      </div>`).join('')}</template>
    </section>`
}

/** The cards of all results. */
export function renderCardList(cards, foundations) {
  const byId = new Map(cards.map(c => [c.id, c]))
  const foundationById = new Map(foundations.map(f => [f.id, f]))
  return `<section id="paper-map">
      <h2>All results</h2>
      <div class="pc-list">
      ${cards.map(c => renderCard(c, byId, foundationById)).join('\n      ')}
      </div>
    </section>`
}

export const CARDS_CSS = `
    .pc-note { margin: 0 0 12px; color: var(--muted) }
    .pc-pick { border: 1px solid var(--line-strong); border-radius: 9px; background: var(--surface) }
    .pc-pick-bar { display: flex; flex-wrap: wrap; align-items: center; gap: 8px 16px; padding: 12px 15px 8px }
    .pc-pick-bar .top-btn { margin-left: auto }
    .pc-views { display: inline-flex; border: 1px solid var(--line-strong); border-radius: 7px; overflow: hidden }
    .pc-views[hidden] { display: none }
    .pc-views button { border: 0; padding: 0 16px; min-height: 40px; background: var(--surface); color: var(--ink); font: 600 .9rem var(--sans); cursor: pointer }
    .pc-views button[aria-pressed="true"] { background: var(--plum-fill); color: #fff }
    .pc-legend { display: flex; flex-wrap: wrap; gap: 4px 14px; font-size: .875rem; color: var(--muted) }
    .pc-legend span { display: inline-flex; align-items: center; gap: 6px }
    .pc-legend svg { flex-shrink: 0 }
    .pc-pick[data-view="list"] .pc-legend { visibility: hidden }
    .pc-map { overflow-x: auto; padding: 0 12px 12px }
    .pc-map[hidden], .pc-pick ul[hidden] { display: none }
    .bp-svg { display: block; margin: 0 auto; width: 100%; height: auto }
    .bp-edge { fill: none; stroke: var(--edge); stroke-width: 1.45 }
    .bp-node { cursor: pointer; outline: none }
    .bp-node:hover .bp-shape { stroke-width: 3px }
    .bp-node:focus-visible .bp-shape { stroke-width: 4px; stroke: var(--accent) }
    .bp-label { font: 600 ${MAP_LABEL}px var(--sans); text-anchor: middle; dominant-baseline: central; pointer-events: none }
    .bp-node.is-chosen .bp-shape { stroke-width: 4.5px }
    .bp-edge.is-focused { stroke: var(--accent); stroke-width: 2.4; marker-end: url(#bp-arrow-accent) }
    @media screen {
      /* Hollow rather than transparent, so that no arrow shows through a label. */
      .pc-map .bp-node.is-dimmed .bp-shape { fill: var(--surface); stroke-opacity: .55 }
      .pc-map .bp-node.is-dimmed .bp-label { fill: var(--muted) }
      .bp-edge.is-dimmed { opacity: .25 }
      [data-theme="dark"] .bp-status-proved .bp-shape { fill: #1b4332; stroke: #52b788 }
      [data-theme="dark"] .bp-status-proved .bp-label { fill: #d8f3dc }
      [data-theme="dark"] .bp-status-fixed .bp-shape { fill: #4a3210; stroke: #f59e0b }
      [data-theme="dark"] .bp-status-fixed .bp-label { fill: #fef3c7 }
      [data-theme="dark"] .bp-status-counterexample .bp-shape { fill: #4c1625; stroke: #fb7185 }
      [data-theme="dark"] .bp-status-counterexample .bp-label { fill: #ffe4e6 }
      [data-theme="dark"] .bp-status-out_of_scope .bp-shape { fill: #231e2b; stroke: #8d8299 }
      [data-theme="dark"] .bp-status-out_of_scope .bp-label { fill: #c4bacc }
      [data-theme="dark"] .bp-status-library .bp-shape { fill: #2e2340; stroke: #c3a6f0 }
      [data-theme="dark"] .bp-status-library .bp-label { fill: #ece6ef }
      [data-theme="dark"] .bp-lib-cluster rect { fill: #1d1727; stroke: #5a4d63 }
      [data-theme="dark"] .bp-lib-cluster text { fill: #c3a6f0 }
    }
    .pc-pick ul { list-style: none; margin: 0; padding: 4px 10px 12px; display: grid; grid-template-columns: repeat(auto-fill, minmax(min(100%, 290px), 1fr)); gap: 2px 10px }
    .pc-pick li a { display: flex; align-items: center; justify-content: space-between; gap: 8px; min-height: 40px; padding: 4px 8px; border-radius: 6px; color: var(--ink); font-size: .92rem; line-height: 1.3 }
    .pc-pick li a:hover { background: var(--paper-alt); text-decoration: none }
    .pc-pick li a[aria-current] { background: var(--wash-plum); color: var(--plum); font-weight: 600 }
    .pc-proof { margin-top: 16px; border: 2px solid var(--plum); border-radius: 12px; background: var(--paper); scroll-margin: 10px }
    .pc-proof[hidden] { display: none }
    .pc-bar { position: sticky; top: 0; z-index: 2; display: flex; align-items: center; gap: 8px; padding: 7px 8px 7px 14px; border-radius: 10px 10px 0 0; border-bottom: 1px solid var(--line-strong); background: var(--wash-plum) }
    .pc-bar h3 { margin: 0; flex: 1; font-size: 1.05rem; line-height: 1.3; color: var(--plum); outline: none }
    .pc-proof .top-btn, .pc-pick .top-btn { flex-shrink: 0; min-height: 36px; display: inline-flex; align-items: center; font-size: .9rem }
    .pc-tools { display: flex; flex-wrap: wrap; justify-content: center; gap: 8px; padding: 12px 14px 0 }
    .pc-tools .top-btn[hidden] { display: none }

    .pc-figure { position: relative; display: grid; grid-template-columns: minmax(0, 1fr); gap: 48px; padding: 14px }
    .pc-row { display: flex; justify-content: center; align-items: center; gap: 16px }
    .pc-lane { flex: 0 0 8px; align-self: stretch }
    .pc-arrows { position: absolute; inset: 0; width: 100%; height: 100%; pointer-events: none; overflow: visible; color: var(--edge) }
    .pc-arrows path { fill: none; stroke: currentColor; stroke-width: 2 }
    .pc-arrows path.on { color: var(--accent); stroke-width: 3 }
    .pc-arrows path.off { opacity: .25 }
    .pc-card { position: relative; min-width: 0; padding: 13px 16px; border: 1px solid var(--line-strong); border-radius: 10px; background: var(--surface); font-size: .95rem; line-height: 1.6; overflow-wrap: anywhere }
    .pc-row .pc-card { flex: 0 1 310px; padding: 8px 12px; font-size: .875rem; line-height: 1.45 }
    .pc-row .pc-card.pc-alone { flex-basis: 440px }
    .pc-row .pc-card.pc-goal { border-color: var(--plum); box-shadow: 0 0 0 1px var(--plum) }
    .pc-row .pc-card p { margin-top: 6px }
    .pc-row .pc-card:has(.pc-lean[open]) { flex-basis: 100% }
    .pc-row .pc-card.pc-foundation { flex-basis: 235px; background: var(--wash-plum) }
    .pc-foundation strong { color: var(--plum) }
    .pc-card.pc-near { border-color: var(--accent); box-shadow: 0 0 0 1px var(--accent) }
    .pc-row .pc-card header { margin-bottom: 3px }
    .pc-card header { display: flex; flex-wrap: wrap; align-items: baseline; justify-content: space-between; gap: 4px 10px; margin-bottom: 6px }
    .pc-card h3 { margin: 0; font-size: 1rem; line-height: 1.35 }
    .pc-card .pill, .pc-pick .pill { font-size: .875rem; font-weight: 600 }
    .pc-statement { overflow-x: auto; overflow-y: hidden; padding-bottom: 2px }
    .pc-card p { margin: 8px 0 0 }
    .pc-finding { font-size: .9rem; padding-left: 10px; border-left: 3px solid var(--fixed-line) }
    .pc-alert { padding: 6px 10px; border: 1px solid var(--counter-line); border-radius: 6px; background: var(--counter-bg); color: var(--counter) }
    .pc-links { font-size: .875rem; display: flex; flex-wrap: wrap; align-items: center; gap: 6px }
    .pc-links > span { color: var(--muted) }
    .pc-link { border: 1px solid var(--line-strong); border-radius: 999px; padding: 3px 10px; color: var(--ink); background: var(--paper) }
    .pc-link:hover { border-color: var(--accent); color: var(--accent); text-decoration: none }
    .pc-link-lib { background: var(--wash-plum); color: var(--plum) }
    .pc-figure .pc-card:not(.pc-goal) .pc-used { display: none }
    .pc-lean { margin: 8px 0 0; font-size: .875rem }
    .pc-lean summary { cursor: pointer; min-height: 30px; padding-top: 4px; color: var(--plum) }
    .pc-lean pre { margin: 4px 0 6px; padding: 10px 12px; overflow-x: auto; background: var(--paper-alt); border-radius: 7px; font: .8125rem/1.55 var(--mono) }
    .pc-lean pre code { background: none; padding: 0; font-size: inherit; overflow-wrap: normal }
    .pc-list { display: grid; grid-template-columns: minmax(0, 1fr); gap: 12px }
    @media (pointer: coarse) { .pc-proof .top-btn, .pc-pick .top-btn { min-height: 40px } .pc-link { min-height: 40px; display: inline-flex; align-items: center } .pc-lean summary { padding: 9px 0 } }
    /* An arrow already shows this link. */
    @media (min-width: 721px) { .pc-figure .pc-drawn { display: none } }
    @media (max-width: 720px) {
      .pc-figure { gap: 10px; padding: 10px }
      .pc-row { flex-direction: column; align-items: stretch; gap: 10px }
      .pc-row .pc-card.pc-card { flex: none }
      .pc-arrows, .pc-lane { display: none }
    }
    @media print {
      .pc-proof.pc-proof, .pc-views, .pc-pick .top-btn { display: none }
      .pc-map { display: block !important; overflow: visible }
      .bp-svg { min-width: 0 !important; max-width: 100% !important }
      .pc-pick ul { display: none !important }
      .pc-card { break-inside: avoid }
    }`

/** Browser code. Call \`proofFigure()\` after the maths is typeset, so that copies include it. */
export const CARDS_JS = `
    ${orderRows}
    ${lanePath}
    function proofFigure() {
      const section = document.getElementById('whole-paper');
      const panel = document.getElementById('pc-proof');
      const figure = document.getElementById('pc-figure');
      const title = document.getElementById('pc-title');
      const more = document.getElementById('pc-more');
      const unfold = document.getElementById('pc-unfold');
      const full = document.getElementById('pc-map');
      const fullHref = full && full.getAttribute('href');
      const pick = section.querySelector('.pc-pick'), map = pick.querySelector('.pc-map');
      const nodes = [...map.querySelectorAll('[data-node-id]')], edges = [...map.querySelectorAll('[data-from]')];
      const source = new Map(), rests = new Map(), foundations = new Set();
      const collect = (el, isFoundation) => {
        source.set(el.dataset.card, el);
        rests.set(el.dataset.card, JSON.parse(el.dataset.rests));
        if (isFoundation) foundations.add(el.dataset.card);
      };
      for (const el of document.querySelectorAll('.pc-list .pc-card')) collect(el, false);
      for (const el of document.getElementById('pc-foundations').content.children) collect(el, true);
      let current = null, whole = false, lean = false, near = null;
      let cards = new Map(), lanes = new Map(), routes = [], perRow = 0;

      // Level 0 is the chosen result. Every other card is just above the cards that use it, so arrows
      // point down, and a full level sends the next cards further up.
      function levels(goal) {
        const order = [], seen = new Set();
        (function visit(id) {
          if (seen.has(id) || !rests.has(id)) return;
          seen.add(id);
          rests.get(id).forEach(visit);
          order.push(id);
        })(goal);
        const depth = new Map(order.map(id => [id, 0]));
        for (const id of order.slice().reverse()) {
          for (const u of rests.get(id)) if (depth.has(u)) depth.set(u, Math.max(depth.get(u), depth.get(id) + 1));
        }
        const out = new Map(), count = [];
        const users = id => order.filter(v => rests.get(v).includes(id));
        for (const id of order.sort((a, b) => depth.get(a) - depth.get(b) || foundations.has(a) - foundations.has(b))) {
          let d = Math.max(-1, ...users(id).map(v => out.get(v))) + 1;
          while (count[d] >= perRow) d++;
          count[d] = (count[d] ?? 0) + 1;
          out.set(id, d);
        }
        return out;
      }

      // Scroll the map sideways to the chosen result, if it is not in view.
      function centre() {
        if (!current) return;
        const n = nodes.find(n => n.dataset.nodeId === current).getBoundingClientRect(), m = map.getBoundingClientRect();
        if (n.left < m.left || n.right > m.right) map.scrollLeft += n.left + n.width / 2 - m.left - m.width / 2;
      }

      // Light up a result and everything it rests on in the map. Without a result, show the map plain.
      function light(all) {
        const lit = new Set([...all.keys()].flatMap(id => [id, ...rests.get(id)]));
        for (const n of nodes) {
          const id = n.dataset.nodeId;
          n.classList.toggle('is-dimmed', all.size > 0 && !lit.has(id));
          n.classList.toggle('is-chosen', id === current);
          if (!foundations.has(id)) n.setAttribute('aria-pressed', id === current);
        }
        for (const e of edges) {
          e.classList.toggle('is-focused', all.has(e.dataset.to));
          e.classList.toggle('is-dimmed', all.size > 0 && !all.has(e.dataset.to));
        }
        for (const a of pick.querySelectorAll('[data-proof]')) {
          if (a.dataset.proof === current) a.setAttribute('aria-current', 'true');
          else a.removeAttribute('aria-current');
        }
        if (full) full.href = fullHref + (current ? '#' + encodeURIComponent(current) : '');
      }

      // The last step only: the result and what it directly rests on. The whole proof on request.
      const room = () => figure.clientWidth < ${ROWS.width} ? ${ROWS.narrow} : ${ROWS.wide};
      function build() {
        perRow = room();
        const all = levels(current), direct = rests.get(current);
        const rows = [];
        for (const [id, d] of all) if (whole || id === current || direct.includes(id)) (rows[d] ??= []).push(id);
        const shown = new Set(rows.flat());
        const edges = [...shown].flatMap(id => rests.get(id).filter(u => shown.has(u)).map(u => [u, id]));
        const layout = orderRows(rows.filter(Boolean).reverse(), edges);
        routes = edges.map(([u, v]) => layout.route(u, v));
        cards = new Map();
        lanes = new Map();
        figure.replaceChildren();
        const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
        svg.setAttribute('class', 'pc-arrows');
        svg.setAttribute('aria-hidden', 'true');
        figure.append(svg);
        for (const ids of layout.rows) {
          const row = document.createElement('div');
          row.className = 'pc-row';
          for (const id of ids) {
            if (layout.lanes.has(id)) {
              const lane = document.createElement('span');
              lane.className = 'pc-lane';
              lanes.set(id, lane);
              row.append(lane);
              continue;
            }
            const card = source.get(id).cloneNode(true);
            card.removeAttribute('id');
            card.classList.toggle('pc-goal', id === current);
            card.classList.toggle('pc-alone', ids.filter(x => !layout.lanes.has(x)).length === 1);
            const details = card.querySelector('details');
            if (details) details.open = lean;
            // An arrow shows each link to a card in the figure, and a button the others.
            const links = [...card.querySelectorAll('.pc-rests a')];
            for (const a of links) a.classList.toggle('pc-drawn', shown.has(a.dataset.to));
            card.querySelector('.pc-rests')?.classList.toggle('pc-drawn', links.every(a => shown.has(a.dataset.to)));
            cards.set(id, card);
            row.append(card);
          }
          figure.append(row);
        }
        title.textContent = 'Steps to ' + source.get(current).querySelector('h3').textContent;
        const hidden = all.size - cards.size;
        more.hidden = !whole && !hidden;
        more.textContent = whole ? 'Show only the last step' : 'Show the whole proof (' + hidden + ' more)';
        light(all);
        near = null;
        draw();
        centre();
      }

      // An arrow goes straight down through the rows, in a lane where it passes one, and moves sideways
      // only between them. So it never touches another card. It ends straight, so its head points down.
      function draw() {
        const svg = figure.querySelector('.pc-arrows');
        if (!svg || getComputedStyle(svg).display === 'none') return;
        const f = figure.getBoundingClientRect();
        const box = id => (cards.get(id) ?? lanes.get(id)).getBoundingClientRect();
        const middle = id => box(id).left + box(id).width / 2;
        const band = id => (cards.get(id) ?? lanes.get(id)).parentElement.getBoundingClientRect();
        // Spread the ends over the side of a card, in the order of where the arrows come from or go to.
        const port = (id, other, others) => {
          const ends = [...new Set(others)].sort((a, b) => middle(a) - middle(b));
          return box(id).left + box(id).width * (ends.indexOf(other) + 1) / (ends.length + 1) - f.left;
        };
        const marker = (id, color) => '<marker id="' + id + '" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="12" markerHeight="12" markerUnits="userSpaceOnUse" orient="auto"><path d="M0 0L8 4L0 8z" style="fill:' + color + ';stroke:none"/></marker>';
        const drawn = routes.map(route => {
          const u = route[0], v = route.at(-1), on = near === u || near === v;
          const d = lanePath([
            { x: port(u, route[1], routes.filter(r => r[0] === u).map(r => r[1])), top: box(u).bottom - f.top, bottom: band(u).bottom - f.top },
            ...route.slice(1, -1).map(id => ({ x: middle(id) - f.left, top: band(id).top - f.top, bottom: band(id).bottom - f.top })),
            { x: port(v, route.at(-2), routes.filter(r => r.at(-1) === v).map(r => r.at(-2))), top: band(v).top - f.top - 14, bottom: box(v).top - f.top - 1 },
          ]);
          return { on, path: '<path class="' + (on ? 'on' : near ? 'off' : '') + '" d="' + d + '" marker-end="url(#' + (on ? 'pc-tip-on' : 'pc-tip') + ')"/>' };
        });
        svg.innerHTML = '<defs>' + marker('pc-tip', 'var(--edge)') + marker('pc-tip-on', 'var(--accent)') + '</defs>' +
          drawn.sort((a, b) => a.on - b.on).map(x => x.path).join('');
      }

      function point(id) {
        if (id === near) return;
        near = id;
        for (const [other, card] of cards) {
          card.classList.toggle('pc-near', !!id && (rests.get(id).includes(other) || rests.get(other).includes(id)));
        }
        draw();
      }
      const cardOf = e => e.target.closest?.('.pc-card')?.dataset.card ?? null;
      figure.addEventListener('mouseover', e => point(cardOf(e)));
      figure.addEventListener('mouseleave', () => point(null));
      figure.addEventListener('focusin', e => point(cardOf(e)));
      figure.addEventListener('focusout', e => { if (!figure.contains(e.relatedTarget)) point(null); });
      figure.addEventListener('toggle', draw, true);

      const calm = matchMedia('(prefers-reduced-motion: reduce)');
      const reveal = el => el.scrollIntoView({ block: 'nearest', behavior: calm.matches ? 'auto' : 'smooth' });
      function show(id) {
        if (!source.has(id) || foundations.has(id)) return false;
        current = id;
        whole = false;
        panel.hidden = false;
        build();
        title.focus({ preventScroll: true });
        reveal(panel);
        return true;
      }
      function close() {
        const node = nodes.find(n => n.dataset.nodeId === current);
        current = null;
        panel.hidden = true;
        light(new Map());
        if (node && !map.hidden) node.focus({ preventScroll: true });
        reveal(pick);
      }
      const clear = () => { close(); history.pushState(null, '', location.pathname + location.search); };
      const fromHash = () => {
        let hash = location.hash;
        try { hash = decodeURIComponent(hash); } catch {}
        return hash.startsWith('#proof-') ? hash.slice(7) : null;
      };
      document.addEventListener('click', e => {
        const a = e.target.closest?.('a[data-proof]');
        if (!a || e.ctrlKey || e.metaKey || e.shiftKey || !show(a.dataset.proof)) return;
        e.preventDefault();
        history.pushState(null, '', '#proof-' + encodeURIComponent(a.dataset.proof));
      });
      window.addEventListener('popstate', () => {
        const id = fromHash();
        if (id) show(id);
        else if (!location.hash && current) close();
      });
      const choose = id => {
        if (foundations.has(id)) {
          const href = source.get(id).querySelector('a')?.getAttribute('href');
          if (href) window.open(href, '_blank', 'noopener');
        }
        else if (id === current) clear();
        else if (show(id)) history.pushState(null, '', '#proof-' + encodeURIComponent(id));
      };
      for (const n of nodes) {
        n.addEventListener('click', () => choose(n.dataset.nodeId));
        n.addEventListener('keydown', e => {
          if (e.key !== 'Enter' && e.key !== ' ') return;
          e.preventDefault();
          choose(n.dataset.nodeId);
        });
      }

      // The map keeps its labels readable, so it scrolls sideways where the page is too narrow.
      const svg = map.querySelector('svg'), width = +svg.getAttribute('width'), readable = width * ${MIN_LABEL / MAP_LABEL};
      svg.style.minWidth = readable + 'px';
      svg.style.maxWidth = width + 'px';
      const views = [...pick.querySelectorAll('[data-view]')];
      function view(name) {
        pick.dataset.view = name;
        map.hidden = name !== 'map';
        pick.querySelector('ul').hidden = name === 'map';
        for (const b of views) b.setAttribute('aria-pressed', b.dataset.view === name);
        centre();
      }
      for (const b of views) b.onclick = () => view(b.dataset.view);
      views[0].parentElement.hidden = false;
      view('map');
      map.scrollLeft = (map.scrollWidth - map.clientWidth) / 2;
      document.getElementById('pc-close').onclick = clear;
      panel.addEventListener('keydown', e => { if (e.key === 'Escape') clear(); });
      more.onclick = () => { whole = !whole; build(); };
      unfold.onclick = () => {
        lean = !lean;
        unfold.textContent = lean ? 'Hide Lean' : 'Show Lean';
        unfold.setAttribute('aria-pressed', lean);
        for (const d of figure.querySelectorAll('details')) d.open = lean;
      };

      const linked = fromHash();
      if (linked) show(linked);
      new ResizeObserver(() => current && room() !== perRow ? build() : draw()).observe(figure);
      document.fonts?.ready.then(draw);
    }`
