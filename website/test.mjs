import { createHash } from 'node:crypto'
import {
  blueprintPdfOut,
  blueprintWebOut,
  built,
  docGenOut,
  hasBuiltBlueprintPdf,
  hasBuiltBlueprintWeb,
  hasBuiltDocs,
} from './build.mjs'
import test from 'node:test'
import assert from 'node:assert/strict'
import { execFileSync, spawnSync } from 'node:child_process'
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, posix } from 'node:path'
import vm from 'node:vm'
import { addReferences, bibliography, finishPage, isReadingPage, styleReadingPage } from './lib/blueprint.mjs'
import {
  blueprintNodes, findCycle, missingArrows, omittedArrows, proseArrows, stripTexComments, unsupportedArrows,
} from './lib/blueprint-uses.mjs'
import { catalog, root, searchIndex } from './lib/catalog.mjs'
import { graphData } from './lib/dependencies.mjs'
import { graph, icon, modulePage, page, pagesUrl, publishedRevision, source } from './lib/html.mjs'
import { anchors, links, mathProblems } from './lib/markdown.mjs'
import { fullName, projectMeta } from './lib/meta.mjs'
import { modules as moduleNotes } from './lib/notes.mjs'
import { paperMaps } from './lib/papers.mjs'
import { externalPapers } from './lib/share.mjs'
import candogan2011 from './lib/papers/candogan2011.mjs'
import external from './lib/papers/external.mjs'
import mondererShapley1996b from './lib/papers/mondererShapley1996b.mjs'
import { buildGraph, catalogInspection, generateReport, renderBibtex, renderHtmlReport, validateManifest, verifyWitness } from '../scripts/paper-report/generate.mjs'
import { compactGraph } from '../scripts/paper-report/graph.mjs'
import { GRAPH_VIEW_JS } from '../scripts/paper-report/graph-view.mjs'
import { lanePath, orderRows } from '../scripts/paper-report/lanes.mjs'
import { getReferences } from '../scripts/paper-report/references.mjs'
import { readableStatement } from '../scripts/paper-report/verification.mjs'
import { checkBibliography } from '../scripts/check-references.mjs'

const data = catalog()
const dist = root + 'website/dist/'
const read = file => readFileSync(dist + file, 'utf8')
const gData = graphData(data)
const sIndex = searchIndex(data)

function validDocHref(url) {
  const [path, fragment] = url.split('#')
  if (path === 'docs/index.html') return true
  const validMods = new Set(data.files.map(f => modulePage(f)))
  if (!validMods.has(path)) return false
  if (fragment && !data.byId.has(decodeURIComponent(fragment))) return false
  return true
}

function walkTex(dir) {
  const out = []
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, entry.name)
    if (entry.isDirectory()) out.push(...walkTex(full))
    else if (entry.name.endsWith('.tex')) out.push(full)
  }
  return out
}

test('the paper showcase covers the journal in print order and separates the preprint', () => {
  const html = read('papers.html')
  const maps = paperMaps(data)
  const p = maps.find(m => m.key === 'CMOP11')
  const journal = p.sections.flatMap(s => s.rows)
  assert.equal(journal.length, 37)
  for (const [kind, n] of Object.entries({ Theorem: 15, Lemma: 12, Proposition: 3, Corollary: 3, Example: 4 }))
    assert.equal(journal.filter(r => r.label.startsWith(kind + ' ')).length, n)
  assert.ok(journal.every((r, i) => !r.d.id.includes('.Companion.') && (!i || journal[i - 1].number <= r.number)))
  assert.deepEqual(p.companion.rows.map(r => [r.label, r.number]),
    [['Footnote 7', 488], ['Lemma 5.4', 31], ['Theorem 5.9', 32]])
  assert.ok(p.companion.rows.every(r => r.d.id.startsWith(p.module + '.Companion.')))
  assert.ok(html.includes('37 published entries'))
  assert.ok(html.includes('https://doi.org/10.1287/moor.1110.0500'))
  assert.ok(html.includes('@article{CMOP11,') && html.includes('474--503'))
  for (const term of ['reciprocal', 'two distinct players', 'positive support', 'zero game',
    'Haar-null', 'generically', 'pure Nash equilibrium exists']) assert.ok(html.includes(term), term)

  const ms = maps.find(m => m.key === 'MS96b')
  const msRows = ms.sections.flatMap(s => s.rows)
  assert.equal(msRows.length, 5)
  assert.deepEqual(msRows.map(r => [r.label, r.number]), [
    ['Lemma 1', 262], ['Theorem A', 262],
    ['Remark 1', 263], ['Remark 2', 264], ['Remark 3', 264],
  ])
  assert.ok(html.includes('href="#CMOP11"') && html.includes('href="#MS96b"'))
  assert.ok(html.includes('5 published entries'))
  assert.ok(html.includes('https://doi.org/10.1006/jeth.1996.0014'))
  assert.ok(html.includes('@article{MS96b,') && html.includes('258--265'))
  for (const term of ['Cesàro mean', 'identical interests', 'Miyasawa', 'Footnote 6',
    'strictly increasing']) assert.ok(html.includes(term), term)
})

test('each paper row links its own Lean declaration, proof graph and source notes', () => {
  const html = read('papers.html')
  for (const paper of paperMaps(data)) {
    const notes = readFileSync(root + paper.notes, 'utf8')
    const anchors = [...notes.matchAll(/^## (.+)$/gm)].map(m => m[1].toLowerCase().replaceAll(' ', '-'))
    let pos = -1
    const rows = paper.sections.flatMap(s => s.rows).concat(paper.companion?.rows ?? [])
    for (const { d, label, note } of rows) {
      const start = html.indexOf('<tr id="' + d.id + '">')
      assert.ok(start > pos, d.id)
      pos = start
      const row = html.slice(start, html.indexOf('</tr>', start))
      assert.ok(row.includes('href="' + page(d) + '"') && row.includes('href="' + graph(d) + '"'), d.id)
      if (note) assert.ok(anchors.includes(note) && row.includes(paper.notes + '#' + note), note)
      assert.ok(sIndex.some(([title, id]) => id === d.id && title.includes(label)), d.id)
      assert.ok(d.dependencies.some(dep => dep.kind === 'Theorem' && dep.file.role !== 'paper'), d.id)
    }
  }
})

test('invalid page numbers, duplicate rows and unlisted wrappers fail the build', () => {
  const copy = structuredClone(candogan2011)
  const rows = copy.sections[0][2]
  const pageNumber = rows[0][1]
  rows[0][1] = 0
  assert.throws(() => paperMaps(data, [copy, mondererShapley1996b]), /Check page/)
  rows[0][1] = pageNumber
  rows.push(rows[0])
  assert.throws(() => paperMaps(data, [copy, mondererShapley1996b]), /duplicate paper result/)
  rows.pop()
  rows.pop()
  assert.throws(() => paperMaps(data, [copy, mondererShapley1996b]), /Unlisted paper results/)
})

test('compiled imports keep MathlibExtras independent and the legacy paper maps opt-in', () => {
  const legacy = [candogan2011.module, mondererShapley1996b.module]
  assert.deepEqual(data.files.filter(f => f.role === 'paper').map(f => f.name).sort(), legacy)
  assert.deepEqual([...data.files.find(f => f.name === 'GameTheoryLib.Papers').imports].sort(), legacy)
  for (const f of data.files) {
    for (const dep of f.imports) {
      if (f.pillar === 'MathlibExtras' && (dep === 'GameTheoryLib' || dep.startsWith('GameTheoryLib.'))) {
        assert.ok(dep.startsWith('GameTheoryLib.MathlibExtras.'), `${f.name} imports ${dep}`)
      }
      if (dep === 'GameTheoryLib.Papers' || dep.startsWith('GameTheoryLib.Papers.')) {
        assert.equal(f.pillar, 'Papers', `${f.name} imports ${dep}`)
      }
    }
  }
})

test('paper wrappers are audited and individually browsable outside core counts and pillars', () => {
  const progress = read('progress.html')
  assert.ok(read('index.html').includes('href="papers.html"'))
  assert.ok(!read('index.html').includes('pillar-Papers'))
  assert.ok(!data.pillars.includes('Papers'))
  assert.ok(!gData.arch.pillars.some(p => p.id === 'Papers'))
  assert.ok(!gData.proofs.pillars.some(p => p.id === 'Papers'))
  const papers = data.theorems.filter(d => d.file.pillar === 'Papers')
  const examples = data.theorems.filter(d => d.file.pillar === 'Examples')
  const core = data.theorems.length - papers.length - examples.length
  for (const [n, label] of [[core, 'Library theorems'], [examples.length, 'Example theorems'], [papers.length, 'Paper wrappers']])
    assert.ok(progress.includes('<strong>' + n + '</strong>' + label), label)
  for (const d of papers) {
    assert.equal(gData.arch.meta['module-' + d.file.name].role, 'paper')
    assert.ok(gData.proofs.meta[d.id] && progress.includes(page(d)), d.id)
  }
})

test('the Papers tab links Formalized papers and Formalize your paper with verified tutorials', () => {
  const papersHtml = read('papers.html')
  const formalizeHtml = read('formalize.html')
  assert.ok(papersHtml.includes('class="switch section-switch"'))
  assert.ok(papersHtml.includes('href="formalize.html"'))
  assert.ok(formalizeHtml.includes('class="switch section-switch"'))
  assert.ok(formalizeHtml.includes('aria-current="page" href="papers.html"'))
  assert.ok(formalizeHtml.includes('<a href="formalize.html" aria-current="page">Formalize your paper</a>'))
  assert.ok(formalizeHtml.includes('<script defer src="formalize.js?v='))
  const scope = formalizeHtml.match(/<section class="guide-part" id="paper-scope">([\s\S]+?)<\/section>/)?.[1]
  for (const term of ['downstream', 'MathlibExtras/', 'Examples/', 'hypothesis', 'conditional',
    'exclusions', '<code>fixed</code>', 'paper.json', 'Candogan2011', 'MondererShapley1996b', 'ARCHITECTURE.md#paper-formalizations']) {
    assert.ok(scope?.includes(term), 'Missing paper scope guidance on ' + term)
  }
  assert.equal((formalizeHtml.match(/<details class="guide-step"[^>]* open>/g) ?? []).length, 0, 'Part II steps should start collapsed below Part I')
  for (const anchor of ['agents', 'report-outputs', 'manual', 'setup', 'model-picker', 'tutorial-nash', 'tutorial-stackelberg', 'tutorial-poa', 'tutorial-noregret', 'tutorial-dynamic', 'next-steps']) {
    assert.ok(formalizeHtml.includes(`id="${anchor}"`), `Missing section anchor #${anchor}`)
  }
  assert.ok(formalizeHtml.includes('AGENTS.md') && formalizeHtml.includes('Starter prompt') && formalizeHtml.includes('exact LaTeX') && formalizeHtml.includes('Blind LaTeX audit'))
  assert.ok(formalizeHtml.includes('sample-dep-graph.html') && formalizeHtml.includes('sample-report.html') && formalizeHtml.includes('scripts/paper-report/generate.mjs'))
  assert.equal((formalizeHtml.match(/<div class="table-wrap"[^>]*><table class="audit guide-table"/g) ?? []).length, 2, 'Guide tables should scroll on narrow screens')
  assert.ok(!formalizeHtml.includes('role="menu'), 'Site navigation should use plain links')
  assert.ok(formalizeHtml.indexOf('id="agents"') < formalizeHtml.indexOf('id="manual"'), 'Part I (agents) should come before Part II (manual)')
  for (const [file, symbol] of [
    ['CustomGameNash.lean', 'cournot_nash_iff'],
    ['StackelbergCommitment.lean', 'cournot_firstMover_advantage'],
    ['PriceOfAnarchy.lean', 'pigou_isSmooth'],
    ['NoRegretLearning.lean', 'hedge_smooth_cost_le'],
    ['DynamicFeedbackNash.lean', 'policy_isFeedbackNash'],
  ]) {
    assert.ok(existsSync(join(root, 'tests', 'Formalize', file)), `Missing tutorial file ${file}`)
    assert.ok(formalizeHtml.includes(file) && formalizeHtml.includes(symbol), `Tutorial ${file} not embedded`)
  }
})

test('one Library item groups the API docs, blueprint and examples, and the dependency graph keeps the menu', () => {
  for (const file of ['index.html', 'examples.html', 'papers.html', 'dependencies.html']) {
    const nav = read(file).match(/<nav id="nav"[\s\S]*?<\/nav>/)[0]
    const topNav = nav.replace(/<div class="nav-menu">[\s\S]*?<\/div>/g, '')
    const top = [...topNav.replace(/<svg[\s\S]*?<\/svg>/g, '').matchAll(/>([^<>]+)<\/a>/g)].map(m => m[1])
    assert.deepEqual(top, ['Overview', 'Library', 'Dependencies', 'Papers', 'Progress', 'Get Started'], file)
    const caretLabels = [...topNav.matchAll(/>([^<>]+)<svg class="nav-caret"[^>]*aria-hidden="true"[\s\S]*?<\/svg><\/a>/g)].map(m => m[1])
    assert.deepEqual(caretLabels, ['Library', 'Papers'], file)
    assert.equal(nav.split('class="nav-caret"').length - 1, 2, file)
    assert.equal(nav.split('aria-current').length, 2, file)
    for (const url of ['docs/index.html', 'blueprint/index.html', 'examples.html']) assert.ok(nav.includes(`href="${url}"`), file + ' → ' + url)
  }
  assert.ok(!icon('chevron').includes('nav-caret'))
  assert.match(read('examples.html'), /<nav class="switch section-switch"[\s\S]*?<a href="examples\.html" aria-current="page">Examples<\/a>/)
  const graph = read('dependencies.html')
  for (const id of ['nav', 'search', 'theme', 'menu', 'focus']) assert.equal(graph.split(`id="${id}"`).length, 2, id)
  for (const file of [...built].filter(f => f.endsWith('.html'))) {
    assert.doesNotMatch(read(file), /<a [^>]*href="(?:\.\.\/)?dependencies\.html[^"]*"[^>]*target="_blank"/, file)
  }
})

test('the Lean graphs zoom with the wheel and move by dragging', () => {
  const script = read('graph.js')
  for (const event of ['wheel', 'pointerdown', 'dragstart', 'focusin']) assert.ok(script.includes(`mapEl.addEventListener('${event}'`), event)
  assert.equal(script.match(/setPanZoom\(stage, \w+, canvas\)\n/g).length, 2, 'The overview and the shared graph renderer each set their stage')
  assert.match(read('styles.css'), /@media \(min-width: 821px\) \{\n {2}\.arch-view \{ height: 100% \}\n {2}\.pan-stage /)
})

test('dependencies graph keeps proof sidebar state on Escape and avoids doubled subgroup labels', () => {
  const script = read('graph.js')
  function mountGraph(initialHash) {
    const docListeners = new Map()
    const winListeners = new Map()
    const addListener = (map, type, fn) => {
      if (!map.has(type)) map.set(type, [])
      map.get(type).push(fn)
    }
    const emit = (map, type, ev = {}) => {
      for (const fn of map.get(type) ?? []) fn(ev)
    }

    function matchesSimple(el, sel) {
      if (el.nodeType !== 1) return false
      let rest = sel.trim()
      const attrMatches = []
      rest = rest.replace(/\[([^\]=]+)(?:="([^"]*)")?\]/g, (_, k, v) => {
        attrMatches.push([k, v])
        return ''
      })
      const classes = []
      rest = rest.replace(/\.([a-zA-Z0-9_-]+)/g, (_, c) => { classes.push(c); return '' })
      let id = null
      rest = rest.replace(/#([a-zA-Z0-9_-]+)/g, (_, v) => { id = v; return '' })
      const tag = rest.trim().toLowerCase()
      if (tag && el.tagName !== tag) return false
      if (id && el.id !== id) return false
      for (const c of classes) if (!el.classList.contains(c)) return false
      for (const [k, v] of attrMatches) {
        const val = el.getAttribute(k)
        if (val === null || (v !== undefined && val !== v)) return false
      }
      return true
    }

    function matchesChain(el, selector) {
      const parts = selector.trim().split(/\s+/)
      if (!matchesSimple(el, parts.at(-1))) return false
      let cur = el.parentNode
      for (let i = parts.length - 2; i >= 0; i--) {
        while (cur && !matchesSimple(cur, parts[i])) cur = cur.parentNode
        if (!cur) return false
        cur = cur.parentNode
      }
      return true
    }

    class FakeEl {
      constructor(tag, isSvg = false) {
        this.nodeType = 1
        this.tagName = tag.toLowerCase()
        this.children = []
        this.parentNode = null
        this.attributes = new Map()
        this.dataset = {}
        this.hidden = false
        this.value = ''
        this.scrollTop = 0
        this.clientWidth = 1200
        this.clientHeight = 800
        this.scrollWidth = 1200
        this.scrollHeight = 800
        this.offsetWidth = 1200
        this.offsetHeight = 800
        this._classes = new Set()
        this._text = ''
        this._href = ''
        this._svg = isSvg
        this._listeners = new Map()
        this.style = { setProperty(k, v) { this[k] = v } }
        this.classList = {
          add: (...cs) => cs.forEach(c => this._classes.add(c)),
          remove: (...cs) => cs.forEach(c => this._classes.delete(c)),
          toggle: (c, force) => (force === undefined ? (this._classes.has(c) ? (this._classes.delete(c), false) : (this._classes.add(c), true)) : (force ? (this._classes.add(c), true) : (this._classes.delete(c), false))),
          contains: c => this._classes.has(c),
        }
        if (isSvg) this._svgClass = { baseVal: '' }
      }
      get className() { return this._svg ? this._svgClass : [...this._classes].join(' ') }
      set className(v) {
        if (this._svg) { this._svgClass.baseVal = v; return }
        this._classes = new Set(String(v).split(/\s+/).filter(Boolean))
      }
      get href() { return this._href }
      set href(v) { this._href = String(v); this.attributes.set('href', this._href) }
      get hash() { const i = this._href.indexOf('#'); return i >= 0 ? this._href.slice(i) : '' }
      get isConnected() {
        let cur = this
        while (cur.parentNode) cur = cur.parentNode
        return cur === rootEl
      }
      get childElementCount() { return this.children.filter(c => c.nodeType === 1).length }
      get textContent() {
        if (!this.children.length) return this._text
        return this.children.map(c => c.textContent).join('')
      }
      set textContent(v) { this.children = []; this._text = String(v) }
      set innerHTML(v) { this.children = []; this._text = String(v) }
      setAttribute(k, v) {
        this.attributes.set(k, String(v))
        if (k === 'id') this.id = String(v)
        if (k === 'class') this.className = String(v)
        if (k === 'href') this._href = String(v)
      }
      getAttribute(k) {
        if (this.attributes.has(k)) return this.attributes.get(k)
        if (k.startsWith('data-')) {
          const prop = k.slice(5).replace(/-([a-z])/g, (_, c) => c.toUpperCase())
          if (prop in this.dataset) return String(this.dataset[prop])
        }
        return null
      }
      append(...nodes) {
        for (const n of nodes) {
          if (typeof n === 'string') {
            this.children.push({ nodeType: 3, textContent: n, parentNode: this })
          } else if (n && n.nodeType === 11) {
            for (const c of n.children) { c.parentNode = this; this.children.push(c) }
            n.children = []
          } else if (n) {
            n.parentNode = this
            this.children.push(n)
          }
        }
      }
      replaceChildren(...nodes) {
        for (const c of this.children) c.parentNode = null
        this.children = []
        this._text = ''
        this.append(...nodes)
      }
      addEventListener(type, fn) { addListener(this._listeners, type, fn) }
      contains(node) {
        for (let cur = node; cur; cur = cur.parentNode) if (cur === this) return true
        return false
      }
      querySelectorAll(sel) {
        const out = []
        const parts = sel.split(',').map(s => s.trim())
        const walk = node => {
          for (const c of node.children) {
            if (c.nodeType !== 1) continue
            if (parts.some(p => matchesChain(c, p))) out.push(c)
            walk(c)
          }
        }
        walk(this)
        return out
      }
      querySelector(sel) { return this.querySelectorAll(sel)[0] ?? null }
      getBoundingClientRect() { return { width: 0, height: 0, top: 0, left: 0, right: 0, bottom: 0 } }
      scrollIntoView() {}
      scrollTo() {}
    }

    const rootEl = new FakeEl('body')
    const bar = new FakeEl('div'); bar.className = 'graph-bar'
    const sw = new FakeEl('nav'); sw.className = 'switch'
    const aMod = new FakeEl('a'); aMod.href = '#modules'
    const aPrf = new FakeEl('a'); aPrf.href = '#proofs'
    sw.append(aMod, aPrf)
    const focus = new FakeEl('select'); focus.id = 'focus'
    const optDefault = new FakeEl('option'); optDefault.value = 'modules'
    focus.append(optDefault)
    const zoomTools = new FakeEl('div'); zoomTools.className = 'zoom-tools'
    bar.append(sw, focus, zoomTools)

    const area = new FakeEl('div'); area.className = 'map-area'
    const mapEl = new FakeEl('div'); mapEl.className = 'map'
    const modulesView = new FakeEl('div'); modulesView.setAttribute('data-view', 'modules'); modulesView.hidden = true
    const proofsView = new FakeEl('div'); proofsView.setAttribute('data-view', 'proofs'); proofsView.hidden = true
    const inspector = new FakeEl('aside'); inspector.className = 'inspector'; inspector.hidden = true
    mapEl.append(modulesView, proofsView)
    area.append(mapEl, inspector)
    rootEl.append(bar, area)

    const location = { hash: initialHash }
    const history = { replaceState(_s, _t, url) { location.hash = url } }
    const document = {
      activeElement: null,
      querySelector: sel => rootEl.querySelector(sel),
      querySelectorAll: sel => rootEl.querySelectorAll(sel),
      createElement: tag => new FakeEl(tag, false),
      createElementNS: (_ns, tag) => new FakeEl(tag, true),
      createDocumentFragment: () => ({ nodeType: 11, children: [], append(...xs) { this.children.push(...xs) } }),
      createTextNode: t => ({ nodeType: 3, textContent: String(t), parentNode: null }),
      addEventListener: (type, fn) => addListener(docListeners, type, fn),
    }
    const window = { addEventListener: (type, fn) => addListener(winListeners, type, fn) }

    vm.runInNewContext(script, {
      graphData: structuredClone(gData),
      document,
      window,
      location,
      history,
      matchMedia: () => ({ matches: false, addEventListener() {} }),
      ResizeObserver: class { observe() {} },
      requestAnimationFrame: () => 0,
      cancelAnimationFrame: () => {},
      setTimeout: () => 0,
      CSS: { escape: s => s },
    })

    return {
      location,
      focus,
      inspector,
      modulesView,
      proofsView,
      pressEscape: () => emit(docListeners, 'keydown', { key: 'Escape' }),
      navigate: hash => { location.hash = hash; emit(winListeners, 'hashchange') },
    }
  }

  // Opening a proof chain directly and pressing Escape must keep the sidebar's active pillar and module.
  const repeatedTitle = gData.proofs.pillars.find(p => p.id === 'Repeated').title
  const app = mountGraph('#GameTheoryLib.PublicGame.publicFolk')
  assert.equal(app.inspector.hidden, false)
  assert.equal(app.inspector.querySelector('.eyebrow').textContent, `${repeatedTitle} · PublicMonitoring · Folk theorem`)
  assert.ok(app.proofsView.querySelector('.proofs-dag-canvas'))
  const openBefore = app.proofsView.querySelector('.ps-pillar-group.open')
  assert.ok(openBefore?.querySelector('.ps-pillar-link')?.textContent.includes(repeatedTitle))
  assert.equal(app.proofsView.querySelector('.ps-mod-link.active span')?.textContent, 'PublicMonitoring · Folk theorem')

  app.pressEscape()
  assert.equal(app.inspector.hidden, true)
  assert.equal(app.focus.value, 'modules')
  assert.equal(app.location.hash, '#GameTheoryLib.PublicGame.publicFolk')
  assert.ok(app.proofsView.querySelector('.proofs-dag-canvas'))
  const openAfter = app.proofsView.querySelector('.ps-pillar-group.open')
  assert.ok(openAfter?.querySelector('.ps-pillar-link')?.textContent.includes(repeatedTitle),
    'Closing the inspector on a proof chain collapsed the active pillar in the sidebar')
  assert.equal(app.proofsView.querySelector('.ps-mod-link.active span')?.textContent, 'PublicMonitoring · Folk theorem',
    'Closing the inspector on a proof chain cleared the active module in the sidebar')

  // Module overview uses qualified labels (no subgroup shown), while cards/inspector lists avoid repeating the subgroup.
  app.navigate('#modules')
  const repeatedChips = app.modulesView.querySelectorAll('.pillar-card[data-pillar="Repeated"] .pillar-mod-chip')
    .map(el => el.textContent)
  assert.ok(repeatedChips.includes('Approachability definitions'), `Expected qualified overview chip, got: ${repeatedChips}`)

  app.navigate('#module-GameTheoryLib.Repeated.PublicMonitoring.FolkTheorem')
  const card = app.modulesView.querySelector('.mod-card[href="#module-GameTheoryLib.Repeated.PublicMonitoring.FolkTheorem"]')
  assert.equal(card.querySelector('.mod-subgroup')?.textContent, 'PublicMonitoring')
  assert.equal(card.querySelector('strong')?.textContent, 'Folk theorem')
  assert.equal(app.inspector.querySelector('h2')?.textContent, 'Public monitoring folk theorem')

  app.navigate('#module-GameTheoryLib.Repeated.IncompleteInformation.Defs')
  const importLabels = app.inspector.querySelectorAll('.inspector-list a').map(a => a.textContent.trim())
  assert.ok(importLabels.includes('Approachability · Core definitions'), `Expected unqualified cross-subgroup import, got: ${importLabels}`)
  assert.ok(!importLabels.some(l => l.includes('Approachability · Approachability')), `Doubled subgroup in inspector list: ${importLabels}`)
})

test('the blueprint graph gives each view an address, so that Back stays on the page', () => {
  const page = readFileSync(root + 'blueprint/src/dep-graph.html', 'utf8')
  assert.equal(page.split('id="dep-back"').length, 2)
  assert.ok(page.includes('addEventListener("popstate", restoreView)') && page.includes('history.pushState('))
  // Closing a statement must go through the history, or Back would open it again.
  assert.equal(page.match(/\bcloseModals\(\)/g).length, 4, 'Use dismissModal() to close a statement')
  const script = page.slice(page.indexOf('  let renderedKey = null'), page.indexOf('  function currentViewKey()'))
  assert.doesNotThrow(() => new Function(script))
})

test('publication years distinguish books with the same title, editions and draft dates', () => {
  const refs = readFileSync(join(root, 'REFERENCES.md'), 'utf8')
  const bib = readFileSync(join(root, 'blueprint/src/references.bib'), 'utf8')
  function problems(text, register = refs) {
    const errors = []
    checkBibliography(errors, new Map(), register, text)
    return errors
  }
  assert.deepEqual(problems(bib), [])
  // Multi-part publications such as Harsanyi (1967–68) use their first year.
  const series = ['| Key | Role | Source | Scope |', '|---|---|---|---|',
    '| `[Har67]` | Historical | Harsanyi, *Games with Incomplete Information* (1967–68) | Parts I–III |'].join('\n')
  const seriesBib = '@article{Harsanyi1967,\n  title = {Games with Incomplete Information},\n  year = {1967}\n}'
  assert.deepEqual(problems(seriesBib, series), [])
  assert.ok(problems(seriesBib, series.replace('1967–68', '1966–67')).length)

  for (const [key, year, wrong] of [
    ['MaschlerSolanZamir2020', '2020', '1991'],
    ['CandoganMenacheOzdaglarParrilo2011', '2011', '2010'],
    ['TomarRunggerZamani2021', '2021', '2019'],
  ]) {
    const start = bib.indexOf('{' + key + ',')
    assert.ok(start >= 0)
    const end = bib.indexOf('\n}', start)
    const entry = bib.slice(start, end)
    const changed = entry.replace(/(\byear\s*=\s*\{)\d{4}/, (_, field) => field + wrong)
    assert.notEqual(changed, entry)
    assert.ok(problems(bib.replace(entry, changed)).some(e => e.includes(key) && e.includes('expected ' + year)))
  }
  // The key and BibTeX year still agree. Only the draft date matches the published year.
  const swapped = refs.replace(/^(.*Tomar,.*)\(2021\)(.*)\(2019\)/m, '$1(2019)$2(2021)')
  assert.notEqual(swapped, refs)
  assert.ok(problems(bib, swapped).some(e => e.includes('TomarRunggerZamani2021')))
})

test('blueprint graph statements list their sources', () => {
  const sources = bibliography(`<dl class="bibliography">
  <dt><a name="B2020">2</a></dt>
  <dd><p>B. <em>Second</em>, 2020. </p>
</dd>
  <dt><a name="A2010">1</a></dt>
  <dd><p>A. First, 2010. </p>
</dd></dl>`)
  assert.deepEqual(sources.get('B2020'), { number: '2', text: 'B. <em>Second</em>, 2020.' })
  const docs = new Map([['Lib.a', 'Author, *Book* (2nd ed.), Theorem 1 & 2.']])
  const tail = name => `<a class="latex_link" href="s.html#x">LaTeX</a><a href="https://x.org/docs/find/#doc/${name}" class="lean_decl">${name}</a>`
  const cite = key => `<a href="sect9.html#${key}" >1</a>`
  const input = { cited: cite('B2020') + cite('A2010') + cite('B2020') + tail('Lib.a'), documented: tail('Lib.a'), neither: '<a href="s.html#def:b">1</a>' + tail('Lib.b') }
  const out = addReferences(input, sources, docs)
  assert.equal(out.cited.split('<li>').length, 3)
  assert.ok(out.cited.indexOf('A. First') < out.cited.indexOf('B. <em>Second') && !out.cited.includes('Author'))
  assert.ok(out.documented.includes('<li>Author, <em>Book</em> (2nd ed.), Theorem 1 &amp; 2.</li>'))
  assert.equal(out.neither, input.neither)
  assert.deepEqual(addReferences(out, sources, docs), out)
  assert.throws(() => addReferences({ x: cite('A2010') }, sources, docs), /Unexpected blueprint statement/)

  const dir = dist + 'blueprint/dep_graph_data/statements/'
  if (hasBuiltBlueprintWeb && existsSync(dir)) {
    for (const file of readdirSync(dir)) {
      for (const [label, html] of Object.entries(JSON.parse(readFileSync(dir + file, 'utf8')))) {
        if (html.includes('class="cite"')) assert.ok(html.includes('class="dep-sources"'), label)
      }
    }
  }
})

test('the extensive-form pillar uses its Lean umbrella and links its theory modules', () => {
  const pillar = data.files.find(m => m.name === 'GameTheoryLib.ExtensiveForm')
  const html = read('index.html')
  assert.ok(html.includes(`<h3>${pillar.title}</h3>`))
  assert.ok(html.includes(pillar.summary))
  const arch = gData.arch.pillars.find(p => p.id === 'ExtensiveForm')
  const proofs = gData.proofs.pillars.find(p => p.id === 'ExtensiveForm')
  assert.match(pillar.summary, /backward induction.*subgame perfection/)
  assert.equal(arch.summary, pillar.summary)
  assert.equal(proofs.summary, pillar.summary)
  const labels = new Set()
  for (const name of ['Basic', 'NormalForm', 'Behavioral', 'PerfectRecall', 'Kuhn',
    'Subgame', 'BackwardInduction', 'ZeroSum.SaddlePoint', 'Simultaneous', 'FeedbackNash',
    'BoardGame.Zermelo']) {
    const leaf = data.chapters.find(m => m.name === `${pillar.name}.${name}`)
    assert.ok(html.includes(`href="${modulePage(leaf)}"`))
    const id = 'module-' + leaf.name
    assert.ok(arch.modules.includes(id))
    const { shortLabel } = gData.arch.meta[id]
    assert.ok(!labels.has(shortLabel), 'Duplicate tree module label ' + shortLabel)
    labels.add(shortLabel)
    assert.ok(proofs.modules.some(m => m.id === id && m.label === shortLabel))
  }
  assert.deepEqual(arch.subgroups, ['BoardGame', 'ZeroSum'])
  assert.ok(gData.arch.crossEdges.some(e => e.from === 'Dynamic' && e.to === 'ExtensiveForm'))
  for (const edge of gData.arch.crossEdges) {
    const layer = id => gData.arch.pillars.find(p => p.id === id).layer
    assert.ok(layer(edge.from) < layer(edge.to), `Cycle on ${edge.from} -> ${edge.to}`)
  }
  assert.ok(gData.proofs.landmarks.slice(0, 6).includes('GameTheoryLib.ExtensiveGame.exists_isSubgamePerfect'))
  const subtreeTitles = ['PerfectInformation', 'FollowsBackwardInduction', 'IsZeroSum']
    .map(owner => gData.proofs.meta[`GameTheoryLib.GameTree.${owner}.subtree`].title)
  assert.equal(new Set(subtreeTitles).size, subtreeTitles.length)
  for (const [id, title] of [
    ['ExtensiveGame.exists_isSubgamePerfect', /SPE.*backward induction/],
    ['GameTree.IsZeroSum.backwardInduction_values', /security values/],
    ['DynamicGame.isFeedbackNash_iff_isSubgamePerfect', /Feedback Nash/],
    ['Examples.EntryDeterrence.isSubgamePerfect_iff', /accommodation/],
    ['Examples.Centipede.isSubgamePerfect_iff', /centipede/],
  ]) {
    assert.match(gData.proofs.meta['GameTheoryLib.' + id].title, title)
    assert.ok(sIndex.some(([label, name]) => name === 'GameTheoryLib.' + id && title.test(label)))
  }
})

test('the module and proof views identify coupled LQ games and their scalar example', () => {
  const dynamic = data.files.find(m => m.name === 'GameTheoryLib.Dynamic')
  assert.match(dynamic.summary, /coupled LQ Riccati/)
  for (const view of [gData.arch, gData.proofs]) {
    assert.equal(view.pillars.find(p => p.id === 'Dynamic').summary, dynamic.summary)
  }
  assert.equal(gData.arch.meta['module-GameTheoryLib.Dynamic.LQ.ZeroSum.Defs'].shortLabel, 'Zero-sum LQ definitions')
  assert.equal(gData.arch.meta['module-GameTheoryLib.Dynamic.LQ.ZeroSum.Verification'].shortLabel, 'Zero-sum LQ verification')
  assert.equal(gData.arch.meta['module-GameTheoryLib.Dynamic.LQ.Nash.Defs'].shortLabel, 'Nash LQ definitions')
  assert.equal(gData.arch.meta['module-GameTheoryLib.Dynamic.LQ.Nash.Verification'].shortLabel, 'Nash LQ verification')
  assert.match(gData.proofs.meta['GameTheoryLib.NashLQGame.WellPosed.isFeedbackNash'].title, /Coupled Riccati.*Nash/)
  assert.match(gData.proofs.meta['GameTheoryLib.Examples.ScalarLQNash.isFeedbackNash'].title, /Scalar.*Nash/)
})

test('both graph views distinguish static teams from Blackwell experiments', () => {
  const umbrella = data.files.find(m => m.name === 'GameTheoryLib.Information')
  const html = read('index.html')
  assert.ok(html.includes(`<h3>${umbrella.title}</h3>`))
  assert.ok(html.includes(umbrella.summary))
  const arch = gData.arch.pillars.find(p => p.id === 'Information')
  const proofs = gData.proofs.pillars.find(p => p.id === 'Information')
  for (const pillar of [arch, proofs]) {
    assert.equal(pillar.title, umbrella.title)
    assert.equal(pillar.summary, umbrella.summary)
    assert.equal(pillar.color, gData.arch.accents.Information)
  }
  assert.match(umbrella.summary, /Radner.*Blackwell/)
  const groups = {
    Communication: ['Persuasion', 'CheapTalk'],
    Experiments: ['Defs', 'Posterior', 'Blackwell'],
    Teams: ['Defs', 'Radner'],
  }
  assert.deepEqual(arch.subgroups, Object.keys(groups))
  const labels = new Set()
  for (const [group, leaves] of Object.entries(groups)) {
    for (const leaf of leaves) {
      const name = `${umbrella.name}.${group}.${leaf}`
      const id = 'module-' + name
      assert.ok(html.includes(`href="${modulePage(data.chapters.find(m => m.name === name))}"`))
      assert.ok(arch.modules.includes(id))
      const { shortLabel, subgroup } = gData.arch.meta[id]
      assert.equal(subgroup, group)
      assert.ok(!labels.has(shortLabel), `Ambiguous Information chip: ${shortLabel}`)
      labels.add(shortLabel)
      assert.ok(proofs.modules.some(m => m.id === id && m.subgroup === group && m.label === shortLabel))
    }
  }
  for (const from of ['MathlibExtras', 'NormalForm']) {
    assert.ok(gData.arch.crossEdges.some(e => e.from === from && e.to === 'Information'))
  }
  for (const [id, author] of [
    ['GameTheoryLib.StaticTeam.isPersonByPersonOptimal_iff_isTeamOptimal', /Radner/],
    ['GameTheoryLib.Experiment.IsGarblingOf.riskSet_subset', /Blackwell/],
  ]) {
    assert.ok(proofs.featured.includes(id))
    assert.ok(gData.proofs.landmarks.slice(0, 6).includes(id))
    assert.match(gData.proofs.meta[id].title, author)
    assert.ok(sIndex.some(([title, name]) => name === id && author.test(title)))
  }
  assert.equal(gData.arch.meta['module-GameTheoryLib.Examples.Information.BinarySensor'].role, 'example')
  assert.match(gData.proofs.meta['GameTheoryLib.Examples.BinarySensor.minimaxRisk_eq'].title, /Minimax.*binary sensor/)
  assert.equal(gData.proofs.pillars.at(-1).id, 'Examples')
})

test('GitHub renders every formula and resolves every link in the Markdown files', () => {
  const tracked = execFileSync('git', ['ls-files'], { cwd: root, encoding: 'utf8' }).trim().split('\n')
  const known = new Set(tracked)
  for (const file of tracked) {
    for (let dir = posix.dirname(file); dir !== '.'; dir = posix.dirname(dir)) known.add(dir)
  }
  const text = file => readFileSync(root + file, 'utf8').replaceAll('\r\n', '\n')
  const problems = []
  for (const file of tracked.filter(f => f.endsWith('.md') && existsSync(root + f))) {
    for (const p of mathProblems(text(file))) problems.push(`${file}:${p.line}: ${p.why}: ${p.tex}`)
    for (const { url, line } of links(text(file))) {
      if (/^(?:https?:|mailto:)/.test(url)) continue
      const [path, fragment] = url.split('#')
      const target = path ? posix.join(posix.dirname(file), decodeURIComponent(path)).replace(/\/$/, '') : file
      if (target !== '.' && !known.has(target)) problems.push(`${file}:${line}: missing file ${url}`)
      else if (fragment && target.endsWith('.md') && !anchors(text(target)).has(decodeURIComponent(fragment)))
        problems.push(`${file}:${line}: missing heading ${url}`)
    }
  }
  assert.deepEqual(problems, [])
})

test('the Markdown check knows how GitHub treats math', () => {
  const bad = [
    '$\\operatorname{im} A$',
    '$\\{a\\}$',
    '$\\|x\\|$',
    '$a\\,b$',
    '$x^*$',
    '$\\mathcal{P}_{n}$',
    '[a game on $x$ here](b.md)',
    '[$`x`$ first](b.md)',
    '[last $`x`$](b.md)',
    'near-$x$',
    '($f(x)$)',
    '$x$s',
    'a$`x`$',
    '$$\\{a\\}$$',
    '| a | $`|x|`$ |',
    '```math\n\\operatorname{im}\n```',
  ]
  for (const text of bad) assert.equal(mathProblems(text).length, 1, text)
  const good = [
    '$\\mathrm{im} A$ and ($x_i$), $y$.',
    '$`\\{a\\}\\,\\|x^*\\|`$-close',
    '[the $`x`$ case](b.md)',
    '`$\\{a\\}$` in code',
    '```math\n\\{a\\}\n```',
    '```sh\necho $\\{A\\} $B\n```',
    '| a | $x$ |',
  ]
  for (const text of good) assert.deepEqual(mathProblems(text), [], text)
  assert.deepEqual([...anchors('# A `b` & c\n## A `b` & c\n### Lemma 4.4(i)')], ['a-b--c', 'a-b--c-1', 'lemma-44i'])
})

test('authors can list a paper from both pages, and outside papers stay apart from audited ones', () => {
  const archiveSubmit = 'https://github.com/GameTheoryLib/papers/issues/new?template=submit-paper.yml'
  for (const file of ['papers.html', 'formalize.html']) {
    assert.equal(read(file).split(archiveSubmit).length, 2, file)
    assert.ok(read(file).includes('https://github.com/GameTheoryLib/papers/blob/main/CONTRIBUTING.md'), file)
    assert.ok(read(file).includes('CONTRIBUTING.md#contribute-results-from-a-paper'), file)
  }
  assert.ok(anchors(readFileSync(root + 'CONTRIBUTING.md', 'utf8')).has('contribute-results-from-a-paper'))

  const entry = { title: 'A <b>', authors: ['X'], year: 2027, paper: 'https://arxiv.org/abs/1', repo: 'https://github.com/x/y/', commit: 'a'.repeat(40), result: 'R & S.' }
  assert.equal(externalPapers([]), '')
  const html = externalPapers([entry])
  assert.ok(html.includes('not part of our build or axiom audit') && html.includes('A &lt;b&gt;') && html.includes('R &amp; S.'))
  assert.ok(html.includes(`https://github.com/x/y/tree/${entry.commit}`))
  for (const bad of [{ commit: 'main' }, { repo: 'javascript:alert(1)' }, { paper: undefined }, { year: '2027' }, { authors: [] }])
    assert.throws(() => externalPapers([{ ...entry, ...bad }]), /Check the fields/)

  // Verify live listed external papers and /docs/ API validation.
  const papersHtml = read('papers.html')
  assert.ok(external.length >= 2)
  for (const { key } of external) {
    assert.ok(papersHtml.includes(`id="${key}"`), `Missing external paper card #${key}`)
  }
  // Archived papers link to their own folder and to the reports on this site.
  const archived = external.filter(e => e.archived)
  assert.ok(archived.length >= 3)
  for (const { key, commit } of archived) {
    assert.ok(papersHtml.includes(`https://github.com/GameTheoryLib/papers/tree/${commit}/papers/${key}"`), key)
    assert.ok(papersHtml.includes(`https://github.com/GameTheoryLib/papers/blob/${commit}/papers/${key}/NOTES.md"`), key)
    assert.ok(papersHtml.includes(`https://gametheorylib.org/papers/${key}/AUDIT_REPORT.html"`), key)
  }
  assert.ok(papersHtml.includes('id="paper-filter"') && papersHtml.includes('data-filter="core"') && papersHtml.includes('data-filter="community"'))
  assert.ok(papersHtml.includes('class="papers-topic-bar"') && papersHtml.includes('data-topic="potential games"'))
  assert.ok(papersHtml.includes('class="paper-map-details"') && papersHtml.includes('sample-report.html') && papersHtml.includes('sample-dep-graph.html'))
  assert.ok(papersHtml.includes('cmop11-report.html') && papersHtml.includes('cmop11-dep-graph.html'))
  assert.ok(read('cmop11-report.html').includes('Flows and Decompositions of Games') && read('cmop11-dep-graph.html').includes('id="dep-toolbar"'))
  assert.ok(papersHtml.includes('papers.js'))
  const badApi = structuredClone(external[0])
  badApi.uses = ['GameTheoryLib.DoesNotExist']
  assert.throws(() => externalPapers([badApi], data), /Unknown GameTheoryLib declaration/)
})

test('paper status and axiom evidence are independent in every report format', () => {
  const result = { id: 'item', leanDecl: 'P.item', label: 'Item', status: 'fixed', axioms: ['propext'] }
  const excluded = { id: 'open', label: 'Conjecture', status: 'out_of_scope' }
  const manifest = { results: [result, excluded] }
  const good = { id: result.leanDecl, axioms: [] }
  const run = (inspect, expected) => {
    const { graph, counts, outputs } = generateReport({ manifest, inspect })
    assert.equal(graph.verification.status, expected)
    assert.equal(graph.byId.get('item').status, 'fixed')
    assert.equal(counts.fixed, 1)
    assert.equal(counts.out_of_scope, 1)
    assert.equal(graph.verification.total, 1)
    for (const file of ['AUDIT_REPORT.html', 'dep_graph.html', 'README.md', 'AUDIT_REPORT.tex']) {
      assert.ok(outputs[file].includes(expected), file)
      assert.doesNotMatch(outputs[file], /verbatim|depends on axioms:|kernel-verified|0 sorry|\{PASS\}/i)
      if (expected !== 'Verified') assert.doesNotMatch(outputs[file], /only standard axioms|standard axioms only/i)
    }
    return { graph, outputs }
  }
  const preview = run(null, 'Unverified')
  assert.equal(preview.graph.inspectedCount, 0)
  assert.equal(preview.graph.byId.get('item').axioms, null)
  for (const declarations of [[], [{ id: 'Unrelated', axioms: [] }], [{ id: good.id }],
    [{ id: good.id, axioms: null }]]) {
    assert.deepEqual(run({ declarations }, 'Unverified').graph.verification.missing, [good.id])
  }
  const clean = run({ declarations: [good] }, 'Verified')
  assert.deepEqual(clean.graph.byId.get('item').axioms, [])
  assert.ok(clean.outputs['AUDIT_REPORT.html'].includes('P.item — []'))
  assert.equal(clean.graph.byId.get('open').verification, 'Unverified')
  const bad = { ...good, axioms: ['sorryAx', 'Private.assumption'], unexpectedAxioms: [] }
  const failed = run({ declarations: [bad] }, 'Failed')
  assert.deepEqual(failed.graph.byId.get('item').unexpectedAxioms, bad.axioms)
  run({ declarations: [good], unexpectedAxioms: ['P.helper: bad'] }, 'Failed')
  run({ declarations: [good, { ...bad, id: 'P.helper' }] }, 'Failed')
  run({ declarations: [{ ...good, unexpectedAxioms: ['bad'] }] }, 'Failed')

  const inspect = { declarations: [good] }
  const audit = results => buildGraph({ results }, inspect).verification
  for (const rows of [[], [excluded], [{ ...result, leanDecl: null }]]) {
    assert.equal(audit(rows).status, 'Unverified')
  }
  const partial = audit([result, { id: 'missing', label: 'Missing', leanDecl: 'P.missing', status: 'counterexample' }])
  assert.equal(partial.status, 'Unverified')
  assert.equal(partial.checked, 1)
  assert.deepEqual(partial.missing, ['P.missing'])
  assert.throws(() => audit([{ ...result, status: 'verified' }]), /Invalid paper status/)
  assert.throws(() => buildGraph(manifest, { declarations: [good, bad] }), /duplicate inspected/)
  assert.throws(() => buildGraph(manifest, { ...inspect, declarationCount: 2 }), /count/)
  for (const axioms of ['propext', [''], ['sorryAx', null]]) {
    assert.throws(() => buildGraph(manifest, { declarations: [{ ...good, axioms }] }), /Invalid axiom list/)
  }
})

test('paper graph popups distinguish omitted library evidence from a failed inspection', () => {
  const lib = 'GameTheoryLib.A'
  const manifest = { results: [{ label: 'Item', status: 'proved', leanDecl: 'P.item', usesLibrary: [lib] }] }
  const good = { id: 'P.item', axioms: [] }
  for (const [evidence, status, label] of [
    [null, 'Verified', 'No separate evidence'],
    [{ id: lib, axioms: ['Quot.sound'] }, 'Verified', 'Verified [Quot.sound]'],
    [{ id: lib, unexpectedAxioms: ['sorryAx'] }, 'Failed', 'Failed · unexpected axioms [sorryAx]'],
  ]) {
    const inspect = { declarations: evidence ? [good, evidence] : [good] }
    const { graph, outputs } = generateReport({ manifest, inspect })
    assert.equal(graph.verification.status, status)
    assert.deepEqual(graph.byId.get('lib:' + lib).axioms, evidence?.axioms ?? null)
    const { nodes } = JSON.parse(outputs['dep_graph.html'].match(/const DATA = (.+);/)[1])
    assert.equal(nodes['lib:' + lib].axiomLabel, label)
    assert.ok(!outputs['AUDIT_REPORT.html'].includes('class="pc-alert"'))
  }
  // A result that fails the check says so on its own card.
  const failed = generateReport({ manifest, inspect: { declarations: [{ id: 'P.item', axioms: ['sorryAx'] }] } })
  assert.match(failed.outputs['AUDIT_REPORT.html'], /class="pc-alert"><strong>Axiom check failed: sorryAx</)
})

test('paper graph findings fall back to the Lean declaration when no result ID is given', () => {
  const manifest = {
    results: [{ id: 'item', label: 'Item', status: 'fixed', leanDecl: 'P.item' }],
    findings: [{ id: 'correction', kind: 'fixed', title: 'Correction', leanDecl: 'P.item' }],
  }
  const { outputs } = generateReport({ manifest })
  const { nodes, errata } = JSON.parse(outputs['dep_graph.html'].match(/const DATA = (.+);/)[1])
  assert.deepEqual(nodes.item.errataIds, ['correction'])
  assert.equal(errata.correction.title, 'Correction')
  assert.match(outputs['AUDIT_REPORT.html'], /data-card="item"[\s\S]*?<a href="#erratum-correction">Correction<\/a>[\s\S]*?<\/article>/)
})

test('paper CLI distinguishes previews from explicit inspections and rejects ambiguous evidence', () => {
  const dir = mkdtempSync(join(tmpdir(), 'gtl-cli-'))
  try {
    writeFileSync(join(dir, 'paper.json'), JSON.stringify({
      results: [{ label: 'One', status: 'proved', leanDecl: 'P.one' }],
    }))
    const run = (...args) => spawnSync(process.execPath, [
      join(root, 'scripts/paper-report/generate.mjs'), '--manifest', 'paper.json', '--out', 'out', ...args,
    ], { cwd: dir, encoding: 'utf8' })
    const preview = run()
    assert.equal(preview.status, 0, preview.stderr)
    assert.match(preview.stdout, /Unverified/)
    assert.doesNotMatch(preview.stdout, /PASS/)
    assert.notEqual(run('--inspect', 'missing.json').status, 0)
    const inspect = text => {
      writeFileSync(join(dir, 'inspect.json'), text)
      return run('--inspect', 'inspect.json')
    }
    const good = { id: 'P.one', axioms: [] }
    const record = (...declarations) => 'PAPER_INSPECT ' + JSON.stringify({ declarations }) + '\n'
    const bad = record({ ...good, axioms: ['sorryAx'] })
    for (const text of [record(good) + bad, bad + record(good),
      record(good, { id: 'P.helper', axioms: ['sorryAx', null] })]) {
      const rejected = inspect(text)
      assert.notEqual(rejected.status, 0)
      assert.doesNotMatch(rejected.stdout, /Verified/)
      assert.match(readFileSync(join(dir, 'out/README.md'), 'utf8'), /Axioms Unverified/)
    }
    for (const [id, axioms, status, code] of [
      ['P.other', [], 'Unverified', 1], ['P.one', ['sorryAx'], 'Failed', 1], ['P.one', ['Quot.sound'], 'Verified', 0],
    ]) {
      const actual = inspect(record({ id, axioms }))
      assert.equal(actual.status, code, actual.stderr)
      assert.ok(actual.stdout.includes(status))
    }
    const spoof = inspect(JSON.stringify({ source: 'website/catalog.json', declarations: [good] }))
    assert.equal(spoof.status, 0, spoof.stderr)
    assert.match(spoof.stdout, /Verified .*InspectPaper\.lean/)
    for (const file of ['AUDIT_REPORT.html', 'dep_graph.html', 'README.md', 'AUDIT_REPORT.tex']) {
      const report = readFileSync(join(dir, 'out', file), 'utf8')
      assert.match(report, /InspectPaper\.lean/, file)
      assert.doesNotMatch(report, /website\/catalog\.json|--catalog/, file)
      if (file === 'README.md') assert.match(report, /--inspect inspect\.json/)
    }
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

test('paper reports preserve TeX stars and the emphasis around formulas', () => {
  const summary = '**Remark for $2 \\times 2$ games** with *adjoints $D^*$ and $E^*$*'
  const manifest = { results: [{ label: 'Lemma', status: 'proved', summary }] }
  const { outputs } = generateReport({ manifest })
  assert.ok(outputs['AUDIT_REPORT.html'].includes('<strong>Remark for $2 \\times 2$ games</strong> with <em>adjoints $D^*$ and $E^*$</em>'))
  assert.ok(outputs['README.md'].includes('$`D^*`$'))
  assert.deepEqual(mathProblems(outputs['README.md']), [])
})

test('paper-report toolkit generates classical blueprint HTML/SVG/DOT, README, HTML and LaTeX reports', () => {
  const sampleDir = join(root, 'scripts', 'paper-report', 'sample')
  const manifest = JSON.parse(readFileSync(join(sampleDir, 'paper.json'), 'utf8'))
  const blindAuditMd = readFileSync(join(sampleDir, 'BLIND_AUDIT.md'), 'utf8')
  const tmp = mkdtempSync(join(tmpdir(), 'gtl-report-'))
  try {
    const { graph: g, outputs } = generateReport({ manifest, inspect: catalogInspection(data), blindAuditMd, outDir: tmp })
    assert.equal(g.hasUnexpectedAxioms, false)
    assert.equal(g.verification.status, 'Verified')
    assert.deepEqual(mathProblems(outputs['README.md']), [])
    for (const [name, content] of Object.entries(outputs)) {
      assert.ok(readFileSync(join(sampleDir, name), 'utf8') === content, 'Regenerate sample/' + name + ' with --catalog')
    }
    assert.ok(outputs['dep_graph.svg'].includes('<rect') && outputs['dep_graph.svg'].includes('<ellipse'))
    assert.ok(outputs['dep_graph.dot'].includes('shape=box') && outputs['dep_graph.dot'].includes('shape=ellipse'))
    assert.ok(outputs['dep_graph.html'].includes('id="dep-toolbar"') && outputs['dep_graph.html'].includes('id="node-actions"'))
    assert.ok(outputs['README.md'].includes('[![Blueprint dependency graph](dep_graph.svg)]('))
    assert.ok(outputs['README.md'].includes('badge/license-Apache--2.0-475569'))
    assert.ok(outputs['AUDIT_REPORT.html'].includes('class="pc-map"') && outputs['AUDIT_REPORT.html'].includes('dep_graph.html'))
    assert.ok(outputs['AUDIT_REPORT.html'].includes('Modeling Assumptions') && outputs['AUDIT_REPORT.html'].includes('What Lean does not automatically check'))
    assert.ok(outputs['AUDIT_REPORT.html'].includes('View Lean statement') && outputs['AUDIT_REPORT.html'].includes('View axiom evidence'))
    assert.ok(outputs['AUDIT_REPORT.html'].includes('Audit protocol:') && outputs['AUDIT_REPORT.html'].includes('Audit Provenance'))
    assert.ok(outputs['AUDIT_REPORT.html'].includes('Non-vacuity witness (verified)') && outputs['AUDIT_REPORT.html'].includes('Apache-2.0'))
    assert.ok(outputs['AUDIT_REPORT.html'].includes('Copy BibTeX') && renderBibtex(manifest).includes('@article{'))
    assert.ok(outputs['dep_graph.html'].includes('id="btn-export-svg"') && outputs['dep_graph.html'].includes('XMLSerializer'))
    assert.equal(g.witnessAudit?.status, 'Verified')
    assert.deepEqual(validateManifest(manifest), [])
    const priv = generateReport({ manifest: { ...manifest, private: true }, inspect: catalogInspection(data) })
    assert.ok(priv.outputs['AUDIT_REPORT.html'].includes('noindex, nofollow') && priv.outputs['dep_graph.html'].includes('noindex, nofollow'))
    // Layout: wide graphs, code or hidden KaTeX MathML must not widen the page, on screen or in print
    const css = outputs['AUDIT_REPORT.html'].match(/<style>([\s\S]*?)<\/style>/)[1]
    assert.match(css, /\bmain \{[^}]*grid-template-columns: minmax\(0, 1fr\)/)
    assert.match(css, /\.katex \{[^}]*position: relative/)
    assert.match(css.slice(css.indexOf('@media print')), /\.bp-svg \{[^}]*max-width: 100%/)
    assert.match(css.slice(css.indexOf('@media print')), /\[data-copy\][^{]*\{[^}]*display: none !important/)
    assert.doesNotMatch(css.replaceAll('minmax(0, 1fr)', '').replaceAll('minmax(min(100%, 290px), 1fr)', ''), /\b1fr\b/)
    assert.ok(outputs['dep_graph.html'].includes(GRAPH_VIEW_JS))
    assert.ok(outputs['AUDIT_REPORT.tex'].includes('\\begin{tikzpicture}') && outputs['AUDIT_REPORT.tex'].includes('\\begin{tcolorbox}'))
    assert.ok(outputs['AUDIT_REPORT.tex'].includes('\\section*{Modeling Assumptions and What Lean Does Not Check}'))
    assert.ok(outputs['AUDIT_REPORT.tex'].includes('\\textbf{Non-vacuity:}'))
    // Tables of results, assumptions and declarations must split across pages, or long ones lose rows.
    const long = structuredClone(manifest)
    long.results = Array.from({ length: 40 }, (_, i) => ({ ...manifest.results[0], id: `long${i}`, label: `Long result ${i}`, dependsOn: [] }))
    long.errata = []
    const longTex = generateReport({ manifest: long, blindAuditMd }).outputs['AUDIT_REPORT.tex']
    const longTables = longTex.match(/\\begin\{longtable\}[\s\S]*?\\end\{longtable\}/g) ?? []
    assert.equal(longTables.length, 3)
    for (const table of longTables) assert.ok(table.includes('\\endhead') && table.includes('\\endfoot'))
    for (const table of [longTables[0], longTables[2]]) {
      assert.equal((table.match(/Long result \d+/g) ?? []).length, 40)
    }
    assert.equal(longTex.split('\\begin{tabularx}').length - 1, 1, 'Only the short certificate may use tabularx')
    // In LaTeX the results table comes before the findings, and in HTML the map and its proofs. Results
    // and findings link to each other.
    for (const [file, order, links] of [
      ['AUDIT_REPORT.tex', ['\\label{sec:map}', '\\label{sec:errata}', '\\label{sec:scope}', '\\begin{thebibliography}'], ['\\hyperref[finding:1]', 'phantomlabel={finding:1}', '\\hyperref[result:3]', '\\label{result:3}']],
      ['AUDIT_REPORT.html', ['id="whole-paper"', 'id="errata"', 'id="paper-map"', 'id="modeling-scope"', 'id="references"'], ['href="#erratum-second-order-error"', 'id="erratum-second-order-error"', 'href="#result-3"', 'id="result-3"']],
    ]) {
      const text = outputs[file]
      const at = order.map(s => text.indexOf(s))
      assert.ok(at.every((p, i) => p > (at[i - 1] ?? 0)), `${file}: sections out of order`)
      for (const link of links) assert.ok(text.includes(link), `${file}: missing ${link}`)
      assert.ok(text.includes('Formalized by: ') && text.includes('10.5281/zenodo.25460552') && text.includes(manifest.paper.doi))
    }
    // An archived paper also cites its own repository.
    assert.equal(getReferences(manifest).length, 2)
    const archived = getReferences({ ...manifest, repo: 'https://github.com/GameTheoryLib/papers' })
    assert.deepEqual(archived.map(r => r.key), ['gametheorylib', 'paper', 'formalization'])
    const withStrength = structuredClone(manifest)
    withStrength.errata.push({ id: 'str1', kind: 'strengthening', title: 'Weaker hyp', paperRef: 'Thm 1', printed: 'A', issue: 'B', latexFix: 'C' })
    const strOut = generateReport({ manifest: withStrength })
    assert.equal(strOut.counts.strengthenings, 1)
    assert.ok(strOut.outputs['AUDIT_REPORT.html'].includes('tag-strength') && strOut.outputs['AUDIT_REPORT.html'].includes('1 strengthening'))
    const noAudit = generateReport({ manifest })
    assert.ok(noAudit.outputs['AUDIT_REPORT.tex'].includes('\\section*{Formalized Mathematical Statements}'))
  } finally {
    rmSync(tmp, { recursive: true, force: true })
  }
  const sampleHtml = read('sample-report.html')
  assert.ok(sampleHtml.includes('Verification Scorecard') && sampleHtml.includes('sample-dep-graph.html'))
  assert.ok(sampleHtml.includes("window.open(href, '_blank', 'noopener')") && !sampleHtml.includes("querySelector('a').click()"))
  assert.ok(sampleHtml.includes("figure.addEventListener('toggle', draw, true)"))
  const sampleGraphHtml = read('sample-dep-graph.html')
  assert.ok(sampleGraphHtml.includes('id="dep-toolbar"') && sampleGraphHtml.includes('id="node-actions"') && sampleGraphHtml.includes('sample-report.html'))
  assert.ok(!sampleGraphHtml.includes('href="formalize.html"'), 'Sample graph header should stay focused on the paper')
})

test('manifest validation, witness verification, BibTeX escaping, and inspect metadata handle edge cases', () => {
  // validateManifest never throws on non-iterable uses/dependsOn, checks usesLibrary & errata precedence.
  assert.ok(validateManifest({ results: [{ id: 'a', label: 'A', status: 'bogus' }] }).length > 0)
  assert.ok(validateManifest({ results: [{ id: 'a', label: 'A', status: 'proved', kind: 'bogus' }] }).length > 0)
  assert.ok(validateManifest({ results: [{ id: 'a', label: 'A', status: 'proved', uses: 42 }] }).some(e => e.includes('.uses')))
  assert.ok(validateManifest({ results: [{ id: 'a', label: 'A', status: 'proved', dependsOn: 'a' }] }).some(e => e.includes('.dependsOn')))
  assert.ok(validateManifest({ results: [{ id: 'a', label: 'A', status: 'proved', usesLibrary: 'Lib.x' }] }).some(e => e.includes('.usesLibrary')))
  assert.ok(validateManifest({
    libraryNodes: [{ id: 'GameTheoryLib.Foo' }],
    results: [{ id: 'a', label: 'A', status: 'proved', uses: ['GameTheoryLib.Foo'] }],
  }).some(e => e.includes('usesLibrary')))
  assert.ok(validateManifest({
    results: [{ id: 'a', label: 'A', status: 'proved' }, { id: 'a', label: 'B', status: 'proved' }],
  }).some(e => e.includes('Duplicate')))
  assert.ok(validateManifest({
    results: [{ id: 'a', label: 'A', status: 'proved' }],
    errata: [{ id: 'f1', kind: 'bogus', resultId: 'nope' }],
    findings: [],
  }).length >= 2)
  // Derived result IDs (omitted r.id) match across validateManifest and linkFindings.
  const derivedManifest = {
    results: [{ label: 'Thm 1', status: 'fixed', leanDecl: 'P.thm1' }],
    errata: [{ id: 'e1', kind: 'fixed', title: 'Gap', resultId: 'P.thm1' }],
  }
  assert.deepEqual(validateManifest(derivedManifest), [])
  const derivedOut = generateReport({ manifest: derivedManifest })
  assert.ok(derivedOut.outputs['AUDIT_REPORT.html'].includes('href="#erratum-e1"'))

  // verifyWitness covers Unverified, Missing, Failed, Verified (+ referencesResult), and CLI exit code.
  const wManifest = {
    results: [{ id: 'r1', label: 'Main', status: 'proved', leanDecl: 'P.main' }],
    provenance: { nonVacuityWitness: { leanDecl: 'P.ex' } },
  }
  assert.equal(verifyWitness(wManifest, new Map(), new Set(['P.main'])).status, 'Unverified')
  assert.equal(verifyWitness(wManifest, new Map([['P.main', { id: 'P.main', axioms: [] }]]), new Set(['P.main'])).status, 'Missing')
  assert.equal(verifyWitness(wManifest, new Map([['P.ex', { id: 'P.ex', axioms: ['sorryAx'], unexpectedAxioms: ['sorryAx'] }]]), new Set(['P.main'])).status, 'Failed')
  assert.equal(verifyWitness(wManifest, new Map([['P.ex', { id: 'P.ex', axioms: null }]]), new Set(['P.main'])).status, 'Unverified')
  const wOk = verifyWitness(wManifest, new Map([['P.ex', { id: 'P.ex', axioms: ['propext'], usesLocal: ['P.main'] }]]), new Set(['P.main']))
  assert.equal(wOk.status, 'Verified')
  assert.equal(wOk.referencesResult, true)

  const dir = mkdtempSync(join(tmpdir(), 'gtl-wit-'))
  try {
    writeFileSync(join(dir, 'paper.json'), JSON.stringify(wManifest))
    writeFileSync(join(dir, 'inspect.json'), 'PAPER_INSPECT ' + JSON.stringify({
      leanVersion: '4.36.0',
      libraryModules: { 'GameTheoryLib.Foo.bar': 'GameTheoryLib.Foo' },
      declarations: [{ id: 'P.main', axioms: ['propext'] }, { id: 'P.ex', axioms: null }],
    }))
    const unverifiedCli = spawnSync(process.execPath, [
      join(root, 'scripts/paper-report/generate.mjs'), '--manifest', 'paper.json', '--inspect', 'inspect.json', '--out', 'out',
    ], { cwd: dir, encoding: 'utf8' })
    assert.notEqual(unverifiedCli.status, 0, 'CLI must fail when non-vacuity witness is Unverified')
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }

  // inspect.leanVersion auto-fill & inspect.libraryModules deep docsUrl.
  const metaOut = generateReport({
    manifest: { results: [{ id: 'r1', label: 'Main', status: 'proved', leanDecl: 'P.main', usesLibrary: ['GameTheoryLib.Foo.bar'] }] },
    inspect: {
      leanVersion: '4.36.0',
      libraryModules: { 'GameTheoryLib.Foo.bar': 'GameTheoryLib.Foo' },
      declarations: [{ id: 'P.main', axioms: ['propext'] }],
    },
  })
  assert.ok(metaOut.outputs['AUDIT_REPORT.html'].includes('Lean v4.36.0'))
  assert.equal(metaOut.graph.byId.get('lib:GameTheoryLib.Foo.bar').docsUrl, 'https://gametheorylib.org/docs/GameTheoryLib/Foo.html#GameTheoryLib.Foo.bar')

  // renderBibtex escaping, entry types (@inproceedings, @misc), comma/accented author keys, non-ISO auditDate.
  const confBib = renderBibtex({
    repo: 'https://github.com/example/my_paper_lean',
    formalizer: 'Jane Doe',
    provenance: { auditDate: 'December 2026', license: 'Apache-2.0' },
    paper: {
      title: '100% Optimal & #1_test $x$ {a} \\phi',
      authors: ['Erdős, Paul ', 'Müller, Hans'],
      booktitle: 'Proc. FOCS',
      pages: '10–20',
      doi: '10.1007/978-3-030-12345-6_1',
      url: 'https://example.org/a_b?x=1&y=2',
      year: 2025,
    },
  })
  assert.match(confBib, /@inproceedings\{erdos2025,/)
  assert.ok(confBib.includes('100\\% Optimal \\& \\#1\\_test \\$x\\$ \\{a\\} \\textbackslash{}phi'))
  assert.ok(!confBib.includes('\\textbackslash\\{\\}'))
  assert.ok(confBib.includes('doi     = {10.1007/978-3-030-12345-6_1}'))
  assert.ok(confBib.includes('url     = {https://example.org/a_b?x=1&y=2}'))
  assert.ok(confBib.includes('url     = {https://github.com/example/my_paper_lean}'))
  assert.ok(confBib.includes('pages   = {10--20}'))
  assert.match(confBib, /@software\{erdos2025lean,[\s\S]*year\s*=\s*\{2026\}/)
  const preprintBib = renderBibtex({ paper: { title: 'Draft', authors: ['A. Smith '], year: 2027 } })
  assert.match(preprintBib, /@misc\{smith2027,/)
})

test('report cards state every result, its links and its Lean statement', () => {
  const dir = join(root, 'scripts/paper-report/cmop11')
  const manifest = JSON.parse(readFileSync(join(dir, 'paper.json'), 'utf8'))
  const graph = buildGraph(manifest, catalogInspection(data))
  const html = read('cmop11-report.html')
  const unesc = s => s.replaceAll('&quot;', '"').replaceAll('&#39;', "'").replaceAll('&lt;', '<').replaceAll('&gt;', '>').replaceAll('&amp;', '&')
  const cards = new Map(html.match(/<article class="pc-card[\s\S]*?<\/article>/g).map(c => [unesc(c.match(/data-card="([^"]*)"/)[1]), c]))
  assert.deepEqual([...cards.keys()], manifest.results.map(r => r.id))
  const links = (card, group) => [...(card.match(new RegExp(`<p class="pc-links ${group}">.*?</p>`))?.[0] ?? '').matchAll(/data-to="([^"]*)"/g)].map(m => unesc(m[1]))
  for (const r of manifest.results) {
    const card = cards.get(r.id)
    assert.deepEqual(JSON.parse(unesc(card.match(/data-rests="([^"]*)"/)[1])), graph.preds.get(r.id))
    assert.deepEqual(links(card, 'pc-rests'), graph.preds.get(r.id), r.id)
    assert.deepEqual(links(card, 'pc-used'), graph.succs.get(r.id), r.id)
    for (const e of manifest.errata.filter(e => e.resultId === r.id)) assert.ok(card.includes(`href="#erratum-${e.id}"`), e.id)
    assert.ok(card.includes('<pre tabindex="0"><code>theorem ' + r.leanDecl.split('.').at(-1)), 'No Lean statement for ' + r.id)
    assert.ok(html.includes(`data-node-id="${r.id}"`), 'Not on the map: ' + r.id)
  }
  // Lean prints hypotheses that the source declares earlier in the section.
  assert.ok(cards.get('thm5_7').includes('(B : Type*) [Fintype B]') && cards.get('thm5_7').includes('[Nonempty B]'))
  // A definition shows its body.
  const sample = read('sample-report.html')
  assert.match(sample, /<code>def \w+[^<]* :=\n/)
  // Without inspection data the cards still name the declaration.
  const plain = renderHtmlReport(manifest, buildGraph(manifest))
  assert.ok(!plain.includes('<details class="pc-lean">') && plain.includes('<code title="GameTheoryLib.Papers.Candogan2011.theorem5_7">theorem5_7</code>'))
})

test('printed Lean statements drop only the noise of their first line', () => {
  const tidy = (statement, kind = 'Theorem') => readableStatement({ id: 'A.B.foo', kind, statement })
  assert.equal(tidy('A.B.foo.{u_1, u_2} {N : Type u_1} (A : N → Type u_2) : A.B.foo = 1'), 'theorem foo {N : Type*} (A : N → Type*) : A.B.foo = 1')
  // Two variables in one universe, or a universe used again, are not `Type*`.
  assert.equal(tidy('A.B.foo.{u_1} {N M : Type u_1} : True'), 'theorem foo {N M : Type u_1} : True')
  assert.equal(tidy('A.B.foo.{u_1} (N : Type u_1) : Type u_1 :=\n  N', 'Definition'), 'def foo (N : Type u_1) : Type u_1 :=\n  N')
  assert.equal(tidy(undefined), null)
})

test('an arrow that passes a row gets a free lane there', () => {
  // b rests on a, c on b and a, and d on c and a: the arrows from a to c and d share their lane.
  const { rows, lanes, route } = orderRows([['a'], ['b', 'x'], ['c'], ['d']], [['a', 'b'], ['b', 'c'], ['a', 'c'], ['c', 'd'], ['a', 'd']])
  assert.equal(lanes.size, 2)
  assert.deepEqual(rows.map(row => row.filter(id => !lanes.has(id)).sort()), [['a'], ['b', 'x'], ['c'], ['d']])
  assert.deepEqual(route('a', 'b'), ['a', 'b'])
  assert.equal(route('a', 'd').length, 4)
  assert.equal(route('a', 'd')[1], route('a', 'c')[1])
  route('a', 'd').slice(1, -1).forEach((id, i) => assert.ok(rows[i + 1].includes(id)))
  // Two crossing arrows are untangled.
  const untangled = orderRows([['a', 'b'], ['c', 'd']], [['a', 'd'], ['b', 'c']]).rows.map(row => row.join('')).join(' ')
  assert.ok(['ab dc', 'ba cd'].includes(untangled), untangled)
  assert.equal(lanePath([{ x: 1, top: 0, bottom: 2 }, { x: 5, top: 10, bottom: 12 }]), 'M1 0V2C1 6 5 6 5 10V12')
})

test('the map inside a report keeps every row and overlaps nothing', () => {
  for (const name of ['sample', 'cmop11']) {
    const graph = buildGraph(JSON.parse(readFileSync(join(root, 'scripts/paper-report', name, 'paper.json'), 'utf8')))
    const small = compactGraph(graph)
    assert.ok(small.width < graph.width && small.height < graph.height)
    // Every arrow ends pointing down and runs beside the nodes it passes.
    assert.equal(small.paths.size, graph.edges.length)
    for (const [edge, d] of small.paths) {
      const ends = edge.split('\n')
      const [x, from, to] = d.match(/ ([\d.]+) ([\d.]+)V([\d.]+)$/).slice(1).map(Number)
      assert.ok(to - from >= 5 && Math.abs(x - small.positions.get(ends[1]).cx) < small.positions.get(ends[1]).w / 2, edge)
      for (const [, lane, top, bottom] of d.matchAll(/ ([\d.]+) ([\d.]+)V([\d.]+)C/g)) for (const [id, p] of small.positions) {
        const beside = Math.abs(+lane - p.cx) > p.w / 2, apart = p.cy + p.h / 2 < +top || p.cy - p.h / 2 > +bottom
        assert.ok(beside || apart || ends.includes(id), edge + ' runs behind ' + id)
      }
    }
    const boxes = [...small.positions].map(([id, p]) => ({ id, ...p }))
    assert.equal(boxes.length, graph.nodes.length)
    for (const a of boxes) {
      assert.ok(a.cx - a.w / 2 >= 0 && a.cx + a.w / 2 <= small.width && a.cy - a.h / 2 >= 0 && a.cy + a.h / 2 <= small.height, a.id)
      for (const b of boxes) {
        if (a.rank < b.rank) assert.ok(a.cy + a.h / 2 < b.cy - b.h / 2, a.id + ' above ' + b.id)
        if (a.rank === b.rank && a.cx < b.cx) assert.ok(a.cx + a.w / 2 < b.cx - b.w / 2, a.id + ' beside ' + b.id)
      }
    }
  }
})

test('the full-screen graph starts readable on a phone and whole on a desktop', () => {
  // Just enough of a stage to measure: the real gestures need a browser.
  const open = (width, [w, h], opts) => {
    const stage = {
      style: {}, clientWidth: width, classList: { add() {}, remove() {} }, addEventListener() {},
      clientHeight: 700,
    }
    const svg = { getAttribute: name => ({ width: w, height: h })[name] }
    const canvas = { style: {}, querySelector: () => svg }
    const context = { window: { addEventListener() {}, innerHeight: 800 }, ResizeObserver: class { observe() {} } }
    const view = vm.runInNewContext('(() => {' + GRAPH_VIEW_JS + '; return graphView })()', context)(stage, canvas, opts)
    const at = () => canvas.style.transform.match(/-?[\d.]+/g).map(Number)
    return { stage, view, at }
  }
  const page = { pad: 20, maxStart: 1.25 }
  const cmop11 = [1190, 692]

  const phone = open(353, cmop11, page)
  const [x, , scale] = phone.at()
  assert.ok(11.5 * scale >= 8, 'Labels must stay readable')
  assert.equal(Math.round(x + 1190 * scale / 2), Math.round(353 / 2), 'A wide graph starts centred')
  phone.view.zoom(2)
  assert.ok(phone.at()[2] > scale)
  phone.view.reset()
  assert.equal(phone.at()[2], scale)

  const [dx, dy, desk] = open(1078, cmop11, page).at()
  assert.ok(dx >= 20 && dy >= 20 && 1190 * desk <= 1078 - 40, 'The whole graph shows on a desktop')
  assert.equal(open(1078, [300, 200], page).at()[2], 1.25, 'A small graph is not blown up')
})

test('both published reports and graphs use the matching compiled declarations', () => {
  const blueprint = blueprintNodes(walkTex(join(root, 'blueprint/src/chapters')).map(file => readFileSync(file, 'utf8')))
  for (const name of ['sample', 'cmop11']) {
    const rel = 'scripts/paper-report/' + name + '/paper.json'
    const m = JSON.parse(readFileSync(join(root, rel), 'utf8'))
    const html = read(name + '-report.html')
    const graph = read(name + '-dep-graph.html')
    const total = m.results.filter(r => r.status !== 'out_of_scope').length
    assert.ok(html.includes(`Axiom check · Verified · ${total}/${total}`))
    assert.ok(graph.includes('Axioms · Verified'))
    const ids = new Set(m.results.map(r => r.id))
    const anchors = m.results.map((r, i) => r.anchor ?? 'result-' + (i + 1))
    assert.equal(new Set(anchors).size, m.results.length)
    for (const anchor of anchors) assert.ok(html.includes(`id="${anchor}"`), anchor)
    for (const page of [html, graph]) {
      for (const script of page.matchAll(/<script[^>]*>([\s\S]*?)<\/script>/g)) new vm.Script(script[1])
      assert.ok(page.includes('website/catalog.json'))
      assert.doesNotMatch(page, /View verbatim|depends on axioms:|Machine-extracted via InspectPaper/)
      if (page === html) continue
      const { nodes } = JSON.parse(page.match(/const DATA = (.+);/)[1])
      for (const e of m.errata.filter(e => e.resultId)) {
        const targets = Object.values(nodes).filter(n => n.errataIds.includes(e.id))
        assert.deepEqual(targets.map(n => n.id), [e.resultId], e.id)
      }
      for (const n of Object.values(nodes)) {
        if (n.status === 'out_of_scope') continue
        assert.equal(n.verification, 'Verified', n.id)
        assert.deepEqual(n.axioms, data.byId.get(n.leanDecl).axioms, n.id)
      }
    }
    for (const n of m.libraryNodes ?? []) {
      const d = data.byId.get(n.id)
      assert.ok(d, `${rel}: unknown libraryNode ${n.id}`)
      if (n.module) assert.equal(d.file.name, n.module, `${rel}: wrong module for ${n.id}`)
      if (n.blueprintLabel) assert.ok(blueprint.get(n.blueprintLabel)?.lean.includes(n.id), n.id)
    }
    for (const r of m.results ?? []) {
      for (const id of r.dependsOn ?? []) assert.ok(ids.has(id), id)
      for (const id of r.usesLibrary ?? []) assert.ok(m.libraryNodes.some(n => n.id === id), id)
      if (r.status === 'out_of_scope') continue
      const d = data.byId.get(r.leanDecl)
      assert.ok(d, `${rel}: unknown result ${r.leanDecl}`)
      assert.equal(r.kind, d.kind.toLowerCase(), r.leanDecl)
      assert.ok(html.includes(`/blob/${publishedRevision ?? m.commit}/${d.file.path}#L${d.line}`))
      assert.ok(html.includes(`${d.id} — [${d.axioms.join(', ')}]`), d.id)
      if (r.file) assert.equal(d.file.path, r.file, `${rel}: wrong file for ${r.leanDecl}`)
      if (r.line) assert.equal(d.line, r.line, `${rel}: wrong line for ${r.leanDecl}`)
    }
    for (const e of m.errata ?? []) {
      if (e.resultId) assert.ok(ids.has(e.resultId), e.resultId)
      if (!e.leanDecl) continue
      const d = data.byId.get(e.leanDecl)
      assert.ok(d, `${rel}: unknown erratum ${e.leanDecl}`)
      if (e.file) assert.equal(d.file.path, e.file, `${rel}: wrong file for ${e.leanDecl}`)
      if (e.line) assert.equal(d.line, e.line, `${rel}: wrong line for ${e.leanDecl}`)
    }
    const w = m.provenance?.nonVacuityWitness
    if (w?.leanDecl) {
      const d = data.byId.get(w.leanDecl)
      assert.ok(d, `${rel}: unknown nonVacuityWitness ${w.leanDecl}`)
      if (w.file) assert.equal(d.file.path, w.file, `${rel}: wrong file for ${w.leanDecl}`)
      if (w.line) assert.equal(d.line, w.line, `${rel}: wrong line for ${w.leanDecl}`)
    }
  }
})

test('CMOP11 summaries keep the source hypotheses and link each result to its own proof', () => {
  const m = JSON.parse(readFileSync(join(root, 'scripts/paper-report/cmop11/paper.json'), 'utf8'))
  const { outputs } = generateReport({ manifest: m, inspect: catalogInspection(data) })
  assert.deepEqual(mathProblems(outputs['README.md']), [])
  assert.ok(!m.errata.some(e => e.id === 'zero-sum-n-players'))
  const zeroSum = m.errata.find(e => e.id === 'zero-sum-overstatement')
  assert.equal(zeroSum.kind, 'counterexample')
  assert.match(zeroSum.issue, /Footnote 8 .*any number of players/)
  const results = new Map(m.results.map(r => [r.id, r]))
  const paper = paperMaps(data).find(p => p.key === 'CMOP11')
  const rows = [...paper.sections.flatMap(s => s.rows), ...paper.companion.rows]
  for (const r of m.results) {
    const row = rows.find(row => row.d.id === r.leanDecl)
    assert.ok(row && r.label.includes(row.label), r.label)
  }
  const b3 = results.get('thmB_3')
  assert.doesNotMatch(read('cmop11-report.html'), /\^<\/?em>/)
  assert.equal(b3.anchor, 'result-12')
  assert.equal(b3.leanDecl, paper.module + '.theoremB_3')
  for (const text of [b3.summary, b3.statement]) {
    assert.ok(text.includes(String.raw`\prod_i h_i > 1 + \sum_i (h_i^2 - 1)`))
    assert.doesNotMatch(text, /at least three|two players with|h_1 \\ne h_2/i)
  }
  assert.ok(b3.statement.includes('h^M > 1 + M(h^2 - 1)'))
  assert.match(results.get('prop4_1').statement, /nonempty finite player set/)
  assert.match(results.get('thm5_2').statement, /finite nonempty profile space/)
  assert.match(results.get('thm5_7').statement, /h \\ge 1/)
  assert.match(results.get('thm6_3').statement, /nearest potential game/)
  assert.ok(results.get('thm6_3').statement.includes(String.raw`2\alpha/\sqrt{h_m}`))
  for (const id of ['thmB_2', 'corB_1']) assert.match(results.get(id).statement, /Haar-null/)
  assert.match(results.get('companion_5_9').statement, /if and only if .*pure Nash equilibrium/)
})

test('the homepage lists games before support code, with counts and main results', () => {
  const html = read('index.html')
  const titles = [...html.matchAll(/<h3>([^<]+)<\/h3>/g)].map(m => m[1])
  const title = id => data.files.find(f => f.name === 'GameTheoryLib.' + id).title
  assert.deepEqual(titles.slice(-2), [title('MathlibExtras'), title('Examples')])
  assert.equal(titles.length, data.pillars.length)
  assert.ok(html.includes(`<strong>${data.pillars.length - 2}</strong> pillars`))
  assert.ok(html.includes(`<strong>${data.chapters.filter(m => m.role !== 'paper').length}</strong> modules`))
  assert.equal(html.split('class="pillar-highlights"').length - 1, data.pillars.length - 2, 'Give each game pillar a few main results in home.mjs')
})

test('the progress page opens as one closed section per pillar and lists every theorem once', () => {
  const html = read('progress.html')
  const pillars = [...html.matchAll(/<details class="audit-pillar" id="audit-(\w+)">/g)].map(m => m[1])
  assert.deepEqual([...pillars].sort(), [...data.pillars, 'Papers'].sort())
  assert.equal(html.split('<details class="audit-module"').length - 1, data.chapters.length)
  assert.ok(!/<details[^>]* open/.test(html), 'Sections should start closed')
  const list = html.slice(html.indexOf('id="audit-list"'))
  const rows = [...list.matchAll(/<tr( data-h)?><th><a href="([^"]+)"/g)]
  assert.deepEqual(rows.map(m => m[2]).sort(), data.theorems.map(page).sort())
  assert.equal(rows.filter(m => m[1]).length, data.theorems.filter(d => d.audited).length)
})

test('the start page separates using the library from working on it, with checked code', () => {
  const html = read('start.html')
  assert.ok(html.indexOf('id="use"') < html.indexOf('id="develop"'))
  assert.ok(!html.slice(html.indexOf('id="use"'), html.indexOf('id="develop"')).includes('check.mjs'))
  assert.ok(html.includes('pennies_no_pure_nash') && existsSync(root + 'tests/Formalize/Starter.lean'))
})

test('the About page names the authors and a contact, and only the footer links to it', () => {
  const html = read('about.html')
  for (const name of projectMeta.authors.map(fullName)) assert.ok(html.includes(name), name)
  assert.ok(html.includes(`${projectMeta.repo}/issues`) && html.includes('not affiliated with or endorsed by Lean FRO') && html.includes('Soonho Kong'))
  const home = read('index.html')
  assert.ok(home.slice(home.indexOf('<footer>')).includes('href="about.html"'))
  assert.ok(!home.slice(0, home.indexOf('<footer>')).includes('href="about.html"'))
})

test('unknown addresses get a site page, and shared links have a preview image', () => {
  const html = read('404.html')
  assert.ok(html.includes(`<base href="${pagesUrl}/">`) && html.includes('content="noindex"') && !html.includes('rel="canonical"'))
  assert.ok(!read('sitemap.xml').includes('404'))
  for (const file of ['index.html', 'papers.html', 'formalize.html']) {
    assert.ok(read(file).includes(`<meta property="og:image" content="${pagesUrl}/social.png">`), file)
  }
  const png = readFileSync(dist + 'social.png')
  assert.deepEqual([png.readUInt32BE(16), png.readUInt32BE(20)], [1200, 630])
})

test('the logo spells the full library name for screen readers and follows the theme', () => {
  for (const file of ['index.html', 'papers.html', 'sample-report.html']) {
    const link = read(file).match(/<a class="brand"[^]*?<\/a>/)?.[0] ?? ''
    assert.ok(link.includes('aria-label="GameTheoryLib"') && link.includes('<span>TheoryLib</span>'), file)
    assert.ok(link.includes('currentColor') && !/<style|#[0-9a-f]{6}/.test(link), file)
  }
  assert.match(read('index.html'), /<link rel="icon" href="mark\.svg\?v=/)
  assert.ok(read('mark.svg').includes('prefers-color-scheme: dark'))
})

test('each local page, script, image and fragment resolves', () => {
  const pages = new Map(
    [...built].filter(f => f.endsWith('.html') && !/^google[0-9a-f]+\.html$/i.test(f)).map(f => [f, read(f)])
  )
  const docCache = new Map()
  const readDoc = rel => {
    if (!docCache.has(rel)) docCache.set(rel, readFileSync(docGenOut + rel, 'utf8'))
    return docCache.get(rel)
  }

  for (const [file, html] of pages) {
    assert.match(html, /<h1(?: |>)/, file)
    assert.ok(html.includes('data-goatcounter="https://gametheorylib.goatcounter.com/count"'), 'Missing GoatCounter tag in ' + file)
    assert.ok(html.includes('src="https://gc.zgo.at/count.js"'), 'Missing GoatCounter script in ' + file)
    const isSubpage = file === 'docs/index.html' || file === 'blueprint/index.html'
    assert.doesNotMatch(html, /<script\b[^>]*src="(?:\.\.\/)?search-index\.js/, file + ' should lazy-load search-index.js')
    for (const [, attrs] of html.matchAll(/<button\b([^>]*)>/g)) {
      assert.match(attrs, /\btype="(?:button|submit|reset)"/, `Missing button type in ${file}: <button${attrs}>`)
    }
    for (const [, url] of html.matchAll(/(?:href|src|data-src)="([^"]+)"/g)) {
      if (url.startsWith('https://')) continue
      // Scripts, styles and icons carry the hash of the file that this build published.
      const asset = url.match(/^(?:\.\.\/)?([\w-]+\.(?:css|js|svg))(?:\?v=(\w+))?$/)
      if (asset) {
        const hash = createHash('sha256').update(readFileSync(dist + asset[1])).digest('hex').slice(0, 10)
        assert.equal(asset[2], hash, file + ' → ' + url)
        continue
      }
      if (isSubpage) {
        if (url.startsWith('../')) {
          const up = url.slice(3).split('#')[0]
          if (up === 'blueprint.pdf') {
            if (hasBuiltBlueprintPdf) assert.ok(existsSync(dist + 'blueprint.pdf'), file + ' → ' + url)
            continue
          }
          if (up.startsWith('docs/')) {
            assert.ok(validDocHref(url.slice(3)), file + ' → ' + url)
            continue
          }
          if (up.startsWith('blueprint/')) {
            assert.ok(built.has(up) || (hasBuiltBlueprintWeb && existsSync(blueprintWebOut + up.slice(10))), file + ' → ' + url)
            continue
          }
          assert.ok(built.has(up), file + ' → ' + url)
          continue
        }
        if (url === 'index.html') continue
      }
      const [path, fragment] = url.split('#')
      const target = path || file
      if (path === 'blueprint.pdf') {
        if (hasBuiltBlueprintPdf) assert.ok(existsSync(dist + 'blueprint.pdf'), file + ' → ' + url)
        continue
      }
      if (path.startsWith('docs/')) {
        assert.ok(validDocHref(url), file + ' → ' + url)
        if (hasBuiltDocs) {
          const rel = path.slice(5)
          assert.ok(existsSync(docGenOut + rel), `Missing doc-gen4 page ${rel} referenced from ${file}`)
          if (fragment) {
            const decoded = decodeURIComponent(fragment)
            assert.ok(readDoc(rel).includes(`id="${decoded}"`), `Missing doc-gen4 anchor #${decoded} in ${rel}`)
          }
        }
        continue
      }
      if (path.startsWith('blueprint/')) {
        if (hasBuiltBlueprintWeb) {
          assert.ok(existsSync(blueprintWebOut + path.slice(10)), `Missing web blueprint page ${path}`)
        } else {
          assert.ok(built.has(path), file + ' → ' + url)
        }
        continue
      }
      assert.ok(built.has(target), file + ' → ' + url)
      if (fragment) {
        const dest = pages.get(target)
        const decoded = decodeURIComponent(fragment)
        const inGraph = target === 'dependencies.html' && (
          decoded === 'proofs' || decoded === 'modules' || Boolean(gData.pillars[decoded]) || Boolean(gData.nodes[decoded])
        )
        assert.ok(dest.includes(`id="${decoded}"`) || inGraph, file + ' → ' + url)
      }
    }
  }
})

test('blueprint LaTeX \\lean declarations, \\uses labels, \\input files, and built artifacts are valid', () => {
  const srcDir = join(root, 'blueprint', 'src')
  const texFiles = walkTex(srcDir)
  assert.ok(texFiles.length > 0, 'Expected LaTeX files under blueprint/src/')

  const labels = new Set()
  const parsed = []
  for (const file of texFiles) {
    const text = stripTexComments(readFileSync(file, 'utf8'))
    parsed.push({ file, text })
    for (const [, lbl] of text.matchAll(/\\label\{([^}]+)\}/g)) {
      labels.add(lbl.trim())
    }
  }

  const fileNames = new Set(data.files.map(f => f.name))
  let leanDeclCount = 0
  let leanModCount = 0
  let usesCount = 0
  for (const { file, text } of parsed) {
    // Macro files define `\lean` / `\leanmod` / `\uses` themselves using `#1`.
    if (file.replaceAll('\\', '/').includes('/macros/')) continue

    for (const [, raw] of text.matchAll(/\\lean\{([^}]+)\}/g)) {
      for (const decl of raw.split(',').map(s => s.trim()).filter(Boolean)) {
        leanDeclCount++
        assert.ok(data.byId.has(decl), `Blueprint \\lean{${decl}} not found in GameTheoryLib catalog (${file})`)
      }
    }
    for (const [, raw] of text.matchAll(/\\leanmod\{([^}]+)\}/g)) {
      for (const mod of raw.split(',').map(s => s.trim()).filter(Boolean)) {
        leanModCount++
        assert.ok(fileNames.has(mod), `Blueprint \\leanmod{${mod}} not found in GameTheoryLib catalog (${file})`)
      }
    }
    for (const [, raw] of text.matchAll(/\\(?:uses|proves)\{([^}]+)\}/g)) {
      for (const lbl of raw.split(',').map(s => s.trim()).filter(Boolean)) {
        usesCount++
        assert.ok(labels.has(lbl), `Blueprint \\uses/\\proves label "${lbl}" has no matching \\label (${file})`)
      }
    }
    for (const [, inc] of text.matchAll(/\\input\{([^}]+)\}/g)) {
      const target = join(srcDir, inc.endsWith('.tex') ? inc : inc + '.tex')
      assert.ok(existsSync(target), `Blueprint \\input{${inc}} target missing (${file})`)
    }
  }

  assert.ok(leanDeclCount >= 10, `Expected curated \\lean declarations in blueprint, found ${leanDeclCount}`)
  assert.ok(leanModCount >= 10, `Expected \\leanmod module citations in blueprint, found ${leanModCount}`)
  assert.ok(usesCount >= 5, `Expected \\uses edges in blueprint, found ${usesCount}`)

  assert.ok(existsSync(join(srcDir, 'dep-graph.html')), 'Expected custom blueprint/src/dep-graph.html template')
  assert.ok(existsSync(join(root, 'scripts', 'prerender_dep_graph.py')), 'Expected scripts/prerender_dep_graph.py')
  const webTex = readFileSync(join(srcDir, 'web.tex'), 'utf8')
  assert.ok(webTex.includes('tpl=dep-graph.html'), 'Expected blueprint/src/web.tex to enable tpl=dep-graph.html')

  if (hasBuiltBlueprintPdf) {
    const head = readFileSync(dist + 'blueprint.pdf').subarray(0, 5).toString('ascii')
    assert.equal(head, '%PDF-', 'website/dist/blueprint.pdf should be a valid PDF')
    assert.ok(existsSync(blueprintPdfOut))
  }
  if (hasBuiltBlueprintWeb) {
    assert.ok(existsSync(dist + 'blueprint/index.html'), 'Expected copied web blueprint index')
    assert.ok(existsSync(dist + 'blueprint/dep_graph_document.html'), 'Expected copied blueprint dependency graph')
    assert.ok(readFileSync(dist + 'blueprint/index.html', 'utf8').includes('data-goatcounter="https://gametheorylib.goatcounter.com/count"'), 'Missing GoatCounter tag in copied web blueprint')
  }
  if (hasBuiltDocs) {
    assert.ok(readFileSync(dist + 'docs/index.html', 'utf8').includes('data-goatcounter="https://gametheorylib.goatcounter.com/count"'), 'Missing GoatCounter tag in copied doc-gen4 index')
  }
})

test('the \\uses arrows of the blueprint agree with the compiled Lean dependencies', () => {
  const texts = walkTex(join(root, 'blueprint', 'src', 'chapters')).map(file => readFileSync(file, 'utf8'))
  const nodes = blueprintNodes(texts)
  const count = key => [...nodes.values()].reduce((n, node) => n + node[key].length, 0)
  // Every macro must belong to a node, so that no arrow goes unchecked.
  const macros = name => texts.flatMap(t => [...stripTexComments(t).matchAll(new RegExp(`\\\\${name}\\{([^}]*)\\}`, 'g'))])
    .flatMap(m => m[1].split(',').filter(s => s.trim())).length
  assert.equal(count('statement') + count('proof'), macros('uses'), 'A \\uses lies outside the labelled statements and their proofs')
  assert.equal(count('lean'), macros('lean'), 'A \\lean lies outside the labelled statements')

  const cycle = findCycle(nodes)
  assert.equal(cycle, null, `The blueprint has a cycle: ${cycle?.join(' -> ')}`)
  const unsupported = unsupportedArrows(nodes, data.byId, proseArrows)
  assert.ok(!unsupported.length, ['Correct these \\uses, or explain them in proseArrows (website/lib/blueprint-uses.mjs):',
    ...unsupported].join('\n  '))
  const missing = missingArrows(nodes, data.byId, omittedArrows)
  assert.ok(!missing.length, ['Add these arrows, or explain them in omittedArrows (website/lib/blueprint-uses.mjs):',
    ...missing].join('\n  '))

  // A wrong arrow in the real blueprint is caught: coarse equilibrium is not part of correlated equilibrium.
  const ce = nodes.get('def:cmop-ce')
  nodes.set(ce.label, { ...ce, statement: [...ce.statement, 'def:coarse-correlated-eq'] })
  assert.deepEqual(unsupportedArrows(nodes, data.byId, proseArrows),
    ['def:cmop-ce -> def:coarse-correlated-eq (statement): no Lean declaration of def:cmop-ce depends on def:coarse-correlated-eq'])
})

test('the blueprint separates static equilibrium from learning and one-step values from path costs', () => {
  const chapter = name => blueprintNodes([readFileSync(join(root, 'blueprint/src/chapters', name), 'utf8')])
  const games = chapter('03-static.tex')
  const repeated = chapter('06-stochastic.tex')
  assert.ok(games.get('def:coarse-correlated-eq').lean.includes('GameTheoryLib.StrategicGame.IsApproxCCE'))
  assert.ok(repeated.get('def:deviation-loss').lean.includes('GameTheoryLib.StrategicGame.deviationLoss'))
  assert.ok(repeated.get('thm:noregret-cce').statement.includes('def:coarse-correlated-eq'))

  // A prerequisite can pass through a definition in a different chapter.
  const nodes = blueprintNodes(walkTex(join(root, 'blueprint', 'src', 'chapters'))
    .map(file => readFileSync(file, 'utf8')))
  function prerequisites(label) {
    const seen = new Set([label])
    for (const id of seen) {
      for (const dep of nodes.get(id).statement) seen.add(dep)
    }
    return seen
  }
  const contraction = prerequisites('lem:shapley-contraction')
  assert.ok(contraction.has('def:shapley-operator') && contraction.has('def:stochastic-game'))
  assert.ok(!contraction.has('def:trajectory-measure'))
  const cost = prerequisites('def:discounted-cost')
  assert.ok(cost.has('def:stochastic-play') && cost.has('def:stochastic-game') && cost.has('def:trajectory-measure'))
  assert.ok(!cost.has('def:shapley-operator'))
})

test('the arrow check finds wrong, missing and circular arrows and stale exceptions', () => {
  const env = (kind, label, lean, uses) => `\\begin{${kind}}\\label{${label}}\\lean{${lean}}\\uses{${uses}}\\end{${kind}}\n`
  const proof = uses => `\\begin{proof}\\uses{${uses}}\\end{proof}\n`
  const lean = new Map(Object.entries({
    Game: [[], []], Nash: [['Game'], ['Game']], Other: [[], []], helper: [['Nash'], []],
    main: [['Game', 'helper'], ['Game']],
  }).map(([id, [resolvedUses, statementUses]]) => [id, { resolvedUses, statementUses }]))
  const defs = env('definition', 'def:game', 'Game', '') + env('definition', 'def:nash', 'Nash', 'def:game')
    + env('definition', 'def:other', 'Other', '')
  const nodes = (statement, inProof) => blueprintNodes([defs + env('theorem', 'thm:main', 'main', statement) + proof(inProof)])

  // The proof needs Nash only through a lemma without a node. Commented arrows do not count.
  const good = nodes('def:game', 'def:nash')
  assert.deepEqual(good.get('thm:main').proof, ['def:nash'])
  assert.deepEqual(unsupportedArrows(good, lean), [])
  assert.deepEqual(missingArrows(good, lean), [])
  assert.equal(findCycle(good), null)
  assert.deepEqual(blueprintNodes(['\\begin{lemma}\\label{a}\n% \\uses{b}\n\\end{lemma}']).get('a').statement, [])

  const wrong = nodes('def:game, def:other', 'def:other')
  const messages = part => `thm:main -> def:other (${part}): no Lean declaration of thm:main depends on def:other`
  assert.deepEqual(unsupportedArrows(wrong, lean), [messages('statement'), messages('proof')])
  assert.deepEqual(unsupportedArrows(wrong, lean, { 'thm:main -> def:other (statement)': 'Prose.' }), [messages('proof')])
  assert.deepEqual(unsupportedArrows(wrong, lean, {
    'thm:main -> def:other (statement)': 'Prose.', 'thm:main -> def:other (proof)': '',
  }), [messages('proof')], 'An exception needs a reason')

  // An exception is stale when its arrow is gone, and also when Lean supports the arrow.
  for (const arrow of ['thm:main -> def:other (statement)', 'thm:main -> def:game (statement)']) {
    assert.match(unsupportedArrows(good, lean, { [arrow]: 'Prose.' }).join(), /remove this exception/)
  }

  // Nash is needed only by the proof, so the statement lacks only Game. An indirect arrow is enough.
  const missing = nodes('', 'def:nash')
  assert.deepEqual(missingArrows(missing, lean),
    ['thm:main -> def:game: add it to the \\uses of the statement, since main uses Game'])
  assert.deepEqual(missingArrows(missing, lean, { 'thm:main -> def:game': 'Prose.' }), [])
  assert.deepEqual(missingArrows(nodes('def:nash', ''), lean), [])
  assert.match(missingArrows(good, lean, { 'thm:main -> def:game': 'Prose.' }).join(), /remove this exception/)

  const circular = blueprintNodes([env('definition', 'a', 'A', 'b') + env('lemma', 'b', 'B', '') + proof('a')])
  assert.deepEqual(findCycle(circular), ['a', 'b', 'a'])
})

test('all declarations have doc-backed summaries, valid source lines, and doc-gen4 links', () => {
  assert.equal(data.byId.size, data.items.length)
  assert.equal(data.byId.get('GameTheoryLib.DynamicGame.instFiniteHistory').kind, 'Instance')

  const docCache = new Map()
  const readDoc = rel => {
    if (!docCache.has(rel)) docCache.set(rel, readFileSync(docGenOut + rel, 'utf8'))
    return docCache.get(rel)
  }

  for (const f of data.files) {
    assert.ok(f.summary && f.summary !== f.name, 'Expected doc-backed module summary: ' + f.name)
    if (hasBuiltDocs) {
      const rel = modulePage(f).slice(5)
      assert.ok(existsSync(docGenOut + rel), `Missing doc-gen4 file for module ${f.name}`)
    }
  }

  for (const d of data.items) {
    const lines = d.file.source.split('\n')
    assert.ok(lines[d.line - 1].includes(d.name) || d.kind === 'Instance', d.id)
    assert.ok(d.summary.length > 0, d.id)
    if (d.doc.includes('Reference:')) {
      assert.ok(d.reference, 'Expected parsed reference: ' + d.id)
    }
    assert.ok(gData.nodes[d.id], 'Missing graph-data node: ' + d.id)
    assert.equal(gData.nodes[d.id][3], page(d))
    assert.equal(gData.nodes[d.id][4], source(d.file, d.line))
    if (hasBuiltDocs) {
      const rel = modulePage(d.file).slice(5)
      assert.ok(existsSync(docGenOut + rel), `Missing doc-gen4 file for module ${d.file.name}`)
      assert.ok(readDoc(rel).includes(`id="${d.id}"`), `Missing doc-gen4 anchor for ${d.id} in ${rel}`)
    }
  }

  for (const [, , , url] of sIndex) {
    assert.ok(validDocHref(url), 'Invalid search-index doc link: ' + url)
  }

  const examplesHtml = read('examples.html')
  for (const m of data.chapters.filter(c => c.pillar === 'Examples')) {
    assert.ok(examplesHtml.includes(modulePage(m)), 'Missing example doc link on examples.html: ' + m.name)
  }
})

test('every declaration uses only expected axioms and headline audit reports are valid', () => {
  const audited = [...data.audit.matchAll(/^#print axioms\s+(\S+)/gm)].map(m => m[1])
  assert.ok(audited.length > 0)
  for (const id of audited) {
    assert.ok(data.byId.has(id), 'Stale #print axioms entry in Audit.lean: ' + id)
  }
  for (const d of data.items) assert.deepEqual(d.unexpected, [], d.id)
})

test('core game models, zero-sum bridge and dominance proofs are cataloged and linked', () => {
  const game = data.files.find(f => f.name === 'GameTheoryLib.NormalForm.Basic')
  const twoPlayer = data.files.find(f => f.name === 'GameTheoryLib.NormalForm.TwoPlayer')
  const dominance = data.files.find(f => f.name === 'GameTheoryLib.NormalForm.Dominance')
  for (const [file, names] of [
    [game, ['StrategicGame', 'StrategicGame.Profile', 'StrategicGame.deviate',
      'StrategicGame.IsBestResponse', 'StrategicGame.IsNashEquilibrium', 'StrategicGame.IsStrictNashEquilibrium']],
    [twoPlayer, ['TwoPlayerGame', 'ZeroSumGame', 'ZeroSumGame.IsSaddlePoint',
      'ZeroSumGame.isSaddlePoint_iff_isNashEquilibrium']],
    [dominance, ['StrategicGame.StrictlyDominated', 'StrategicGame.Survives',
      'StrategicGame.IsDominanceSolvable', 'StrategicGame.IsNashEquilibrium.survives']],
  ]) {
    for (const name of names) {
      const item = data.byId.get('GameTheoryLib.' + name)
      assert.ok(item, 'Missing declaration: ' + name)
      assert.equal(item.file, file, name)
    }
  }
  const proof = data.byId.get('GameTheoryLib.StrategicGame.IsNashEquilibrium.survives')
  assert.ok(proof.uses.includes('GameTheoryLib.StrategicGame.bestReply_survives_succ'))
  assert.ok(data.byId.get('GameTheoryLib.StrategicGame.isNashEquilibrium_eq_of_dominanceSolvable').uses.includes(proof.id))
})

test('dependency graph preserves proof paths, stays compact, and provides pillar and module views', () => {
  const html = read('dependencies.html')
  // Inspector panels and graph views are rendered dynamically from graph-data.js rather than stamped into huge HTML.
  assert.ok(!html.includes('data-detail='), 'dependencies.html should not embed hidden inspector sections')
  const shell = html.replace(/<noscript>[\s\S]*?<\/noscript>/, '')
  assert.ok(shell.length < 20_000, `dependencies.html shell grew unexpectedly large (${shell.length} bytes)`)
  assert.ok(html.length < 250_000, `dependencies.html grew unexpectedly large (${html.length} bytes)`)
  const fallback = html.match(/<noscript>(<ul class="refs">[\s\S]*?<\/ul>)<\/noscript>/)?.[1] ?? ''
  assert.deepEqual([...fallback.matchAll(/<a href="([^"]+)"/g)].map(m => m[1]), data.chapters.map(modulePage))

  assert.ok(html.includes('<div data-view="modules" class="arch-view" hidden></div>'), 'Missing modules architecture view')
  assert.ok(html.includes('<div data-view="proofs" class="proofs-shell" hidden></div>'), 'Missing proofs workbench view')

  function trace(id, parents, seen = new Set()) {
    for (const p of parents(id)) {
      if (seen.has(p)) continue
      seen.add(p)
      trace(p, parents, seen)
    }
    return seen
  }

  // Every theorem is cataloged in graph-data.js + proof metadata and preserves exact proof-dependency closure.
  assert.ok(gData.proofs && Array.isArray(gData.proofs.pillars) && gData.proofs.pillars.length >= 5, 'Missing proof pillars')
  assert.ok(Array.isArray(gData.proofs.landmarks) && gData.proofs.landmarks.length >= 5, 'Missing landmark theorem list')
  for (const id of gData.proofs.landmarks) {
    assert.ok(gData.proofs.meta[id], 'Landmark theorem missing from proof metadata: ' + id)
  }
  const theoremSet = new Set(data.theorems.map(d => d.id))
  const thmParents = id => (gData.nodes[id]?.[5] ?? []).filter(p => theoremSet.has(p))
  for (const d of data.theorems) {
    assert.ok(gData.nodes[d.id], 'Missing theorem node: ' + d.id)
    assert.ok(gData.proofs.meta[d.id], 'Missing proof metadata: ' + d.id)
    assert.ok(gData.proofs.meta[d.id].title.length > 0, 'Missing humanized title: ' + d.id)
    const lean = id => data.byId.get(id).dependencies.map(p => p.id).filter(p => theoremSet.has(p))
    assert.deepEqual(trace(d.id, thmParents), trace(d.id, lean), d.id)
    assert.ok(thmParents(d.id).every(id => lean(d.id).includes(id)), d.id)
  }

  // Every pillar with theorems has a pillar entry in gData.pillars and gData.proofs.pillars covering all owned theorems.
  const proofPillarById = new Map(gData.proofs.pillars.map(p => [p.id, p]))
  for (const pillar of data.pillars) {
    const owned = data.theorems.filter(d => d.file.pillar === pillar)
    if (!owned.length) continue
    assert.ok(gData.pillars['pillar-' + pillar], 'Missing pillar entry: ' + pillar)
    const pEntry = proofPillarById.get(pillar)
    assert.ok(pEntry, 'Missing proof pillar model: ' + pillar)
    const pSet = new Set(pEntry.theorems)
    for (const d of owned) assert.ok(pSet.has(d.id), `Pillar ${pillar} missing theorem ${d.id}`)
  }

  // Every theory pillar has contiguous chapters in data.chapters and unambiguous shortLabels.
  const seenPillars = new Set()
  let lastPillar = null
  for (const m of data.chapters) {
    if (m.pillar !== lastPillar) {
      assert.ok(!seenPillars.has(m.pillar), `Pillar ${m.pillar} is split across non-contiguous ranges in data.chapters`)
      seenPillars.add(m.pillar)
      lastPillar = m.pillar
    }
  }
  for (const p of gData.arch.pillars) {
    const labels = new Set()
    for (const mid of p.modules) {
      const { shortLabel } = gData.arch.meta[mid]
      assert.ok(!labels.has(shortLabel), `Duplicate shortLabel "${shortLabel}" in pillar ${p.id}`)
      labels.add(shortLabel)
    }
  }

  // Disambiguated subgroup prefixes stay out of theorem-view labels (which already print the subgroup).
  const norm = s => s.toLowerCase().replace(/[^a-z0-9]/g, '')
  for (const p of gData.proofs.pillars) {
    for (const m of p.modules) {
      const am = gData.arch.meta[m.id]
      const expected = am.baseLabel ?? am.shortLabel
      assert.equal(m.label, expected, `Proof module ${m.id} should use unqualified label`)
      if (m.subgroup && !moduleNotes[am.name]?.title) {
        assert.ok(!norm(m.label).startsWith(norm(m.subgroup)),
          `Proof module label repeats subgroup: ${m.subgroup} · ${m.label}`)
      }
    }
  }
  for (const [id, pm] of Object.entries(gData.proofs.meta)) {
    const am = gData.arch.meta[pm.moduleId]
    assert.equal(pm.moduleLabel, am.baseLabel ?? am.shortLabel, `Theorem ${id} should use unqualified moduleLabel`)
  }
  const publicFolkId = 'GameTheoryLib.PublicGame.publicFolk'
  const publicFolkModId = 'module-GameTheoryLib.Repeated.PublicMonitoring.FolkTheorem'
  assert.equal(gData.arch.meta[publicFolkModId].shortLabel, 'Public monitoring folk theorem')
  assert.equal(gData.arch.meta[publicFolkModId].baseLabel, 'Folk theorem')
  assert.equal(gData.proofs.meta[publicFolkId].moduleLabel, 'Folk theorem')
  assert.equal(
    proofPillarById.get('Repeated').modules.find(m => m.id === publicFolkModId)?.label,
    'Folk theorem',
  )

  // Every local module appears in graph-data.js with exact local-import closure and architecture classification.
  const localModules = new Set(data.files.map(f => f.name))
  const byModId = new Map(data.files.map(f => ['module-' + f.name, f]))
  const leanMod = id => byModId.get(id).imports.filter(name => localModules.has(name)).map(name => 'module-' + name)

  // Check compiled transitive imports so a new helper cannot silently undo these boundaries.
  for (const name of ['NormalForm.ApproximateNash', 'NormalForm.Correlated', 'MeanField.FinitePopulation',
    'Repeated.Stochastic.NPlayer.BestResponse', 'Repeated.Learning.FictitiousPlay.Basic']) {
    for (const dep of trace('module-GameTheoryLib.' + name, leanMod)) {
      assert.ok(!dep.startsWith('module-GameTheoryLib.NormalForm.Potential.'), name + ' depends on ' + dep)
    }
  }
  for (const name of ['FictitiousPlay', 'FictitiousPlayTwoPlayer']) {
    const deps = trace('module-GameTheoryLib.Repeated.Learning.' + name, leanMod)
    assert.ok(!deps.has('module-GameTheoryLib.NormalForm.Decomposition.Bimatrix'), name + ' depends on Bimatrix')
  }

  assert.ok(gData.arch && Array.isArray(gData.arch.pillars) && gData.arch.pillars.length >= 4, 'Missing architecture pillar layers')
  const theoryIds = new Set(gData.arch.pillars.flatMap(p => p.modules))
  for (const f of data.files) {
    const id = 'module-' + f.name
    const meta = gData.arch.meta[id]
    assert.ok(gData.nodes[id], 'Missing graph-data module node: ' + id)
    assert.ok(meta && ['theory', 'example', 'paper', 'umbrella'].includes(meta.role), 'Missing architecture metadata for module: ' + id)
    if (meta.role === 'theory') assert.ok(theoryIds.has(id), 'Theory module missing from pillar layers: ' + id)
    assert.deepEqual(trace(id, m => gData.nodes[m][5]), trace(id, leanMod), id)
    assert.ok(gData.nodes[id][5].every(dep => leanMod(id).includes(dep)), id)
  }
  const crossPairs = gData.arch.crossEdges.reduce((n, e) => n + e.pairs.length, 0)
  assert.ok(crossPairs > 0, 'Expected cross-pillar theory module imports')

  // Representative cross-module landmark proof chains remain connected.
  const landmarkChains = [
    ['GameTheoryLib.Examples.MatchingPennies.no_pure_saddle', 'GameTheoryLib.ZeroSumGame.lowerValue_eq_upperValue_iff'],
    ['GameTheoryLib.ZeroSumGame.mixed_minimax', 'GameTheoryLib.ZeroSumGame.exists_isSaddlePointOn'],
    ['GameTheoryLib.Examples.TwoRoute.isNashEquilibrium_iff', 'GameTheoryLib.CongestionGame.isExactPotential_rosenthalPotential'],
    ['GameTheoryLib.TwoPlayerGame.nash_payoff_le_stackelbergValue', 'GameTheoryLib.TwoPlayerGame.exists_isStackelbergEquilibrium'],
    ['GameTheoryLib.Examples.CoupledQuadratic.isNashEquilibrium_iff', 'GameTheoryLib.ConstrainedGame.isNashEquilibrium_iff_solvesVI'],
    ['GameTheoryLib.DynamicGame.Refinement.canGuarantee', 'GameTheoryLib.DynamicGame.Refinement.jointAction_lift'],
    ['GameTheoryLib.DynamicGame.canGuarantee_iff_minimaxValue_le', 'GameTheoryLib.DynamicGame.costToGo_le_of_control'],
    ['GameTheoryLib.Examples.BackupPower.feedback_nash', 'GameTheoryLib.DynamicGame.isFeedbackNash_of_stageNash'],
    ['GameTheoryLib.Invariance.isGreatest_safetySet', 'GameTheoryLib.Invariance.safetySet_stabilizes'],
    ['GameTheoryLib.Examples.SignInvariance.one_message_fails', 'GameTheoryLib.Invariance.canMaintainWith_iff_cover'],
    ['GameTheoryLib.ZeroSumLQGame.WellPosed.posSemidef_riccati', 'GameTheoryLib.ZeroSumGame.StateQuadraticGame.posSemidef_valueMatrix_of_nonneg_zero'],
    ['GameTheoryLib.ZeroSumLQGame.WellPosed.isFeedbackSaddle', 'GameTheoryLib.DynamicGame.isFeedbackSaddle_of_stageSaddle'],
    ['GameTheoryLib.Examples.ScalarLQ.hinf_bound', 'GameTheoryLib.DynamicGame.costToGo_le_of_control'],
    ['GameTheoryLib.NashLQGame.isNashEquilibrium_iff_stationarity', 'GameTheoryLib.MathlibExtras.isGlobalMin_quadratic_iff_mulVec_add_eq_zero'],
    ['GameTheoryLib.NashLQGame.WellPosed.isNashEquilibrium_stageGame_iff', 'GameTheoryLib.NashLQGame.responseMatrix_mul_gain'],
    ['GameTheoryLib.NashLQGame.costToGo_eq', 'GameTheoryLib.DynamicGame.costToGo_eq_of_feedback'],
    ['GameTheoryLib.NashLQGame.WellPosed.isFeedbackNash', 'GameTheoryLib.DynamicGame.isFeedbackNash_of_stageNash'],
    ['GameTheoryLib.Examples.ScalarLQNash.isFeedbackNash', 'GameTheoryLib.NashLQGame.isNashEquilibrium_iff_stationarity'],
    ['GameTheoryLib.Examples.ScalarLQNash.asymmetric_costs', 'GameTheoryLib.Examples.ScalarLQNash.det_responseMatrix'],
    ['GameTheoryLib.Examples.ScalarLQNash.row_deviation', 'GameTheoryLib.DynamicGame.le_costToGo_of_stageNash'],
    ['GameTheoryLib.StaticTeam.isPersonByPersonOptimal_iff_isTeamOptimal', 'GameTheoryLib.MathlibExtras.isMaxOn_iff_fderiv_nonpos'],
    ['GameTheoryLib.Examples.TeamEstimation.binary_isTeamOptimal_iff', 'GameTheoryLib.StaticTeam.isPersonByPersonOptimal_iff_isTeamOptimal'],
    ['GameTheoryLib.Examples.TeamEstimation.isTeamOptimal_iff', 'GameTheoryLib.MathlibExtras.isGlobalMin_quadratic_iff_mulVec_add_eq_zero'],
    ['GameTheoryLib.Examples.NonconvexTeam.not_convexOn_expectedCost', 'GameTheoryLib.StaticTeam.isPersonByPersonOptimal_iff_isTeamOptimal'],
    ['GameTheoryLib.Experiment.IsGarblingOf.bayesRisk_le', 'GameTheoryLib.Experiment.risk_postprocess'],
    ['GameTheoryLib.Experiment.IsGarblingOf.minimaxRisk_le', 'GameTheoryLib.Experiment.postprocess_assoc'],
    ['GameTheoryLib.Examples.BinarySensor.le_crossover', 'GameTheoryLib.Experiment.IsGarblingOf.riskSet_subset'],
    ['GameTheoryLib.Examples.BinarySensor.sensor_postprocess', 'GameTheoryLib.MathlibExtras.weights_iConvexComb_apply'],
    ['GameTheoryLib.Examples.BinarySensor.minimaxRisk_eq', 'GameTheoryLib.Experiment.bayesRisk_le_minimaxRisk'],
    ['GameTheoryLib.Examples.ScalarLQNash.col_deviation', 'GameTheoryLib.DynamicGame.le_costToGo_of_stageNash'],
    ['GameTheoryLib.ExtensiveGame.isNashEquilibrium_iff', 'GameTheoryLib.GameTree.expectedPayoff_eq'],
    ['GameTheoryLib.ExtensiveGame.isMixedNashEquilibrium_iff_support', 'GameTheoryLib.StrategicGame.isNashEquilibrium_mixedExtension_iff'],
    ['GameTheoryLib.ZeroSumStochasticGame.contracting_shapley', 'GameTheoryLib.ZeroSumGame.exists_mixed_saddlePoint'],
    ['GameTheoryLib.ZeroSumStochasticGame.exists_stationary_saddle', 'GameTheoryLib.MathlibExtras.Trajectory.integral_step'],
    ['GameTheoryLib.ExtensiveGame.kuhn', 'GameTheoryLib.GameTree.PerfectRecall.reaching_eq'],
    ['GameTheoryLib.ExtensiveGame.exists_isSubgamePerfect', 'GameTheoryLib.GameTree.FollowsBackwardInduction.isNashEquilibrium'],
    ['GameTheoryLib.GameTree.IsZeroSum.backwardInduction_values', 'GameTheoryLib.ZeroSumGame.IsSaddlePoint.values_eq'],
    ['GameTheoryLib.DynamicGame.isFeedbackNash_iff_isSubgamePerfect', 'GameTheoryLib.GameTree.simultaneous_isSubgamePerfect_iff'],
    ['GameTheoryLib.Examples.EntryDeterrence.isSubgamePerfect_iff', 'GameTheoryLib.ExtensiveGame.exists_isSubgamePerfect'],
    ['GameTheoryLib.Examples.Centipede.isSubgamePerfect_iff', 'GameTheoryLib.ExtensiveGame.exists_isSubgamePerfect'],
    ['GameTheoryLib.ExtensiveGame.exists_behavioralOutcome_eq_mixedOutcome', 'GameTheoryLib.GameTree.behavioralOutcome_weights'],
    ['GameTheoryLib.Examples.MatchingPennies.hedge_gap_le', 'GameTheoryLib.ZeroSumGame.mixedSaddleGap_empirical_eq'],
    ['GameTheoryLib.ZeroSumGame.empirical_cost_errors_le', 'GameTheoryLib.ZeroSumGame.exists_mixed_saddlePoint'],
    ['GameTheoryLib.StrategicGame.isApproxCCE_of_externalRegret_le', 'GameTheoryLib.MathlibExtras.iConvexComb_independentProduct_resample'],
  ]
  for (const [result, prereq] of landmarkChains) {
    assert.ok(trace(result, thmParents).has(prereq), `${result} should depend on ${prereq}`)
  }
})

test('Lean payoffs support the illustrated subgame, elimination rounds and four strict moves', () => {
  const board = data.payoffs
  assert.deepEqual(board.slice(0, 2), [[[1,0],[0,1]], [[0,1],[1,0]]])
  const rounds = ([rows, cols]) => [
    rows.filter(r => !rows.some(s => cols.every(c => board[s][c][0] > board[r][c][0]))),
    cols.filter(c => !cols.some(d => rows.every(r => board[r][d][1] > board[r][c][1]))),
  ]
  const first = rounds([[0,1,2], [0,1]])
  assert.deepEqual(first, [[2], [0,1]])
  assert.deepEqual(rounds(first), [[2], [0]])
  assert.deepEqual(board[2], [[2,1], [2,0]])
  const cycle = [0,1,3,2,0]
  for (const [i, start] of cycle.slice(0, -1).entries()) {
    const mover = 1 - i % 2
    assert.equal(board.flat()[start][mover], 0)
    assert.equal(board.flat()[cycle[i + 1]][mover], 1)
  }
})

test('Google Search Console verification file is published at the site root', () => {
  const file = 'google5563dc5dd6900dc8.html'
  assert.ok(built.has(file), `Missing ${file} in built output`)
  assert.equal(read(file), `google-site-verification: ${file}`)
})

test('robots.txt, sitemap.xml, and canonical links publish the custom domain', () => {
  assert.equal(pagesUrl, 'https://gametheorylib.org')
  const indexHtml = read('index.html')
  assert.ok(indexHtml.includes(`<link rel="canonical" href="${pagesUrl}/">`))
  assert.ok(indexHtml.includes('<title>GameTheoryLib — Game Theory, Control &amp; Information in Lean 4</title>'))
  assert.ok(indexHtml.includes('<meta name="citation_doi" content="10.5281/zenodo.25460552">'))
  assert.ok(indexHtml.includes('https://doi.org/10.5281/zenodo.25460552'))
  assert.ok(!indexHtml.includes('hassanmunif.github.io'))

  assert.ok(built.has('robots.txt'), 'Missing robots.txt in built output')
  const robots = read('robots.txt')
  assert.ok(robots.includes('User-agent: *'))
  assert.ok(robots.includes(`Sitemap: ${pagesUrl}/sitemap.xml`))

  assert.ok(built.has('sitemap.xml'), 'Missing sitemap.xml in built output')
  const sitemap = read('sitemap.xml')
  assert.ok(sitemap.startsWith('<?xml version="1.0" encoding="UTF-8"?>'))
  const locs = [...sitemap.matchAll(/<loc>([^<]+)<\/loc>/g)].map(m => m[1])
  assert.equal(new Set(locs).size, locs.length, 'Duplicate URLs in sitemap.xml')
  for (const rel of ['', 'dependencies.html', 'examples.html', 'papers.html', 'formalize.html', 'progress.html', 'start.html', 'about.html', 'docs/', 'blueprint/', 'blueprint/dep_graph_document.html', 'blueprint.pdf', ...data.files.map(modulePage)]) {
    assert.ok(locs.includes(`${pagesUrl}/${rel}`), `Missing ${pagesUrl}/${rel} in sitemap.xml`)
  }
})

test('blueprint reading pages get the site menu and styles, and the graph page keeps its own', () => {
  const toggle = '<svg  id="toc-toggle" class="icon"><use xlink:href="symbol-defs.svg#icon-list-numbered"></use></svg>'
  const raw = (header, body) => `<html><head>\n</head>\n\n<body>\n<header>\n${toggle}${header}\n</header>\n${body}</body></html>`
  const contents = styleReadingPage(raw('', '<div class="titlepage"></div>'))
  const section = styleReadingPage(raw('\n<h1 id="doc_title"><a href="index.html">Old title</a></h1>', '<div class="proof_heading"></div>'))

  assert.ok(contents.includes('<body class="contents no-proofs">'))
  assert.ok(section.includes('<body>'))
  for (const html of [contents, section]) {
    assert.ok(html.includes(toggle) && !html.includes('Old title'))
    assert.equal(html.split('id="doc_title"').length, 2)
    assert.match(html, /<a href="index\.html" aria-current="page">Blueprint<\/a>/)
    assert.equal(html.split('aria-current').length, 2)
    assert.equal(styleReadingPage(html), html)
  }
  assert.throws(() => styleReadingPage('<html><head></head><body></body></html>'), /Unexpected blueprint page header/)
  assert.ok(!isReadingPage('dep_graph_document.html') && !isReadingPage('symbol-defs.svg'))

  // Every page, the graph included, gets the theme button and loads theme.js before its styles.
  const graph = '<html><head>\n<link rel="stylesheet" href="a.css" /></head><body><header><nav></nav>\n</header></body></html>'
  for (const [name, html] of [['sect0001.html', raw('', '')], ['dep_graph_document.html', graph]]) {
    const finished = finishPage(name, html)
    assert.equal(finished.split('id="theme"').length, 2)
    assert.ok(finished.indexOf('src="../theme.js"') > 0 && finished.indexOf('src="../theme.js"') < finished.indexOf('rel="stylesheet"'))
    assert.equal(finished.includes('../blueprint.css'), isReadingPage(name))
    assert.equal(finishPage(name, finished), finished)
  }
  for (const missing of ['<head>', '</header>']) {
    assert.throws(() => finishPage('dep_graph_document.html', graph.replace(missing, '')), /Unexpected blueprint page header/)
  }

  if (hasBuiltBlueprintWeb) {
    for (const name of readdirSync(dist + 'blueprint').filter(f => f.endsWith('.html'))) {
      const html = read('blueprint/' + name)
      assert.equal(html.includes('href="../blueprint.css?v='), isReadingPage(name), name)
      assert.equal(html.split('id="theme"').length, 2, name)
    }
  }
})

test('theme script applies, switches, saves and follows the shared theme choice', () => {
  const script = read('theme.js')
  function visit({ stored = {}, systemDark = false, blocked = false } = {}) {
    const on = {}
    const listen = (type, fn) => { on[type] = fn }
    const button = { addEventListener: listen, setAttribute(name, value) { this[name] = value } }
    const dataset = {}
    const system = { matches: systemDark, addEventListener: listen }
    vm.runInNewContext(script, {
      document: { documentElement: { dataset }, querySelector: () => button, addEventListener: listen },
      matchMedia: () => system,
      addEventListener: listen,
      localStorage: {
        getItem: key => { if (blocked) throw new Error('blocked'); return stored[key] ?? null },
        setItem: (key, value) => { if (blocked) throw new Error('blocked'); stored[key] = value },
      },
    })
    const early = dataset.theme
    on.DOMContentLoaded()
    return { on, button, dataset, system, stored, early }
  }

  assert.equal(visit().early, 'light')
  assert.equal(visit({ systemDark: true }).early, 'dark')
  assert.equal(visit({ stored: { theme: 'dark' } }).early, 'dark')
  assert.equal(visit({ stored: { theme: 'light' }, systemDark: true }).early, 'light')
  // doc-gen4 can store "system", which means the same as no choice here.
  assert.equal(visit({ stored: { theme: 'system' }, systemDark: true }).early, 'dark')

  const page = visit()
  page.system.matches = true
  page.on.change()
  assert.equal(page.dataset.theme, 'dark')
  assert.equal(page.button['aria-label'], 'Switch to light mode')
  const seen = [1, 2, 3].map(() => { page.on.click(); return page.stored.theme })
  assert.deepEqual(seen, ['light', 'dark', 'light'])
  page.on.change()
  assert.equal(page.dataset.theme, 'light', 'A saved choice wins over the device')
  page.stored.theme = 'dark'
  page.on.storage()
  assert.equal(page.dataset.theme, 'dark')

  const blocked = visit({ blocked: true })
  blocked.on.click()
  assert.equal(blocked.dataset.theme, 'dark')
})

test('every page has the theme toggle, and both palettes are complete and readable', () => {
  for (const file of [...built].filter(f => f.endsWith('.html') && !/^google[0-9a-f]+\.html$/i.test(f))) {
    const html = read(file)
    assert.equal(html.split('id="theme"').length, 2, 'Expected one theme toggle in ' + file)
    assert.ok(html.indexOf('theme.js?v=') > 0 && html.indexOf('theme.js?v=') < html.indexOf('rel="stylesheet"'),
      'theme.js must load before the stylesheet in ' + file)
  }

  const css = read('styles.css')
  const palette = block => Object.fromEntries([...block.matchAll(/--([\w-]+):\s*(#[0-9a-f]{3,6}|rgba?\([^)]*\));/gi)].map(m => [m[1], m[2]]))
  const light = palette(css.match(/^:root \{([\s\S]*?)^\}/m)[1])
  const dark = palette(css.match(/:root\[data-theme="dark"\] \{([\s\S]*?)\n {2}\}/)[1])
  // The banner gradient and its white button look the same in both themes.
  const fixed = ['grad-start', 'grad-mid', 'grad-end', 'plum-dark']
  assert.deepEqual(Object.keys(light).filter(name => !(name in dark)).sort(), [...fixed].sort())
  assert.deepEqual(Object.keys(dark).filter(name => !(name in light)), [])

  const luminance = hex => {
    const full = hex.length === 4 ? [...hex.slice(1)].map(c => c + c).join('') : hex.slice(1)
    const [r, g, b] = full.match(/../g).map(c => parseInt(c, 16) / 255).map(c => c <= .04045 ? c / 12.92 : ((c + .055) / 1.055) ** 2.4)
    return .2126 * r + .7152 * g + .0722 * b
  }
  const contrast = (a, b) => {
    const [hi, lo] = [luminance(a), luminance(b)].sort((x, y) => y - x)
    return (hi + .05) / (lo + .05)
  }
  for (const [theme, colors] of Object.entries({ light, dark })) {
    const check = (name, text, background) => assert.ok(contrast(text, background) >= 4.5,
      `${theme} ${name}: contrast ${contrast(text, background).toFixed(2)}`)
    for (const background of ['bg', 'surface', 'paper', 'paper-alt', 'wash', 'wash-plum']) {
      for (const text of ['ink', 'muted', 'heading', 'accent', 'plum']) check(`${text} on ${background}`, colors[text], colors[background])
    }
    for (const fill of ['accent-fill', 'accent-fill-hover', 'plum-fill']) check(`white on ${fill}`, '#ffffff', colors[fill])
    for (const text of ['comment', 'plum']) check(`${text} on code-bg`, colors[text], colors['code-bg'])
    check('good on good-bg', colors.good, colors['good-bg'])
    check('warning on surface', colors.warning, colors.surface)
  }

  // The blueprint's reading pages and its graph page have their own small palettes.
  const graphPage = readFileSync(root + 'blueprint/src/dep-graph.html', 'utf8')
  const pages = {
    'blueprint.css': [read('blueprint.css'), ['bg', 'surface', 'tint'], ['ink', 'plum', 'magenta']],
    'dep-graph.html': [graphPage, ['bg', 'control', 'control-hover'], ['ink', 'text', 'text-soft', 'accent']],
  }
  for (const [file, [source, backgrounds, texts]] of Object.entries(pages)) {
    const light = palette(source.match(/^ *:root \{([\s\S]*?)^ *\}/m)[1])
    const dark = palette(source.match(/:root\[data-theme="dark"\] \{([\s\S]*?)\n *\}/)[1])
    assert.deepEqual(Object.keys(dark).sort(), Object.keys(light).sort(), file)
    for (const [theme, colors] of Object.entries({ light, dark })) {
      for (const background of backgrounds) for (const text of texts) {
        assert.ok(contrast(colors[text], colors[background]) >= 4.5, `${file} ${theme}: ${text} on ${background}`)
      }
    }
  }

  // Graphs are drawn with light colors, so the graph page must map each of them to a dark one.
  const [styles, script] = [graphPage.slice(0, graphPage.indexOf('</style>')), graphPage.slice(graphPage.indexOf('</style>'))]
  const prerender = readFileSync(root + 'scripts/prerender_dep_graph.py', 'utf8')
  const drawn = new Set([...(script + prerender).matchAll(/["=]"?(#[0-9a-f]{6}|#fff|#333)"/gi)].map(m => m[1].toLowerCase()))
  assert.ok(drawn.size > 10)
  const mapped = new Set([...styles.matchAll(/\[(?:fill|stroke)="(#[0-9a-f]+)"/gi)].map(m => m[1].toLowerCase()))
  // White backdrops are removed, and orange works on both backgrounds.
  assert.deepEqual([...drawn].filter(color => !mapped.has(color) && !['#ffffff', '#ffaa33'].includes(color)), [])
})
