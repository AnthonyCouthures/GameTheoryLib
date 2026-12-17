{
  const area = document.querySelector('.map-area')
  const inspector = area.querySelector('.inspector')
  const pillar = document.querySelector('#pillar')
  const focus = document.querySelector('#focus')
  if (focus && Array.isArray(graphData.groups)) {
    const frag = document.createDocumentFragment()
    for (const [label, ids] of graphData.groups) {
      const group = document.createElement('optgroup')
      group.label = label
      for (const id of ids) {
        const entry = graphData.nodes[id]
        if (!entry) continue
        const opt = document.createElement('option')
        opt.value = id
        opt.textContent = entry[1]
        group.append(opt)
      }
      frag.append(group)
    }
    focus.append(frag)
  }
  const views = [...area.querySelectorAll('[data-view]')]
  const localView = views.find(v => v.dataset.view === 'local')
  const links = [...document.querySelectorAll('.map-tools a')]
  const small = matchMedia('(max-width: 800px)')
  const defaultNode = area.dataset.default || 'proofs'
  const decodeHash = h => { try { return decodeURIComponent(h) } catch { return h } }
  const svgNS = 'http://www.w3.org/2000/svg'
  const glyphPaths = {
    arrow: 'M4 12h16m-7-7 7 7-7 7',
    north: 'M5 19 19 5M6 5h13v13',
  }

  function makeIcon(name, size = 16) {
    const svg = document.createElementNS(svgNS, 'svg')
    svg.setAttribute('aria-hidden', 'true')
    svg.setAttribute('width', String(size))
    svg.setAttribute('height', String(size))
    svg.setAttribute('viewBox', '0 0 24 24')
    svg.setAttribute('stroke', 'currentColor')
    svg.setAttribute('fill', 'none')
    svg.setAttribute('stroke-width', '1.8')
    svg.setAttribute('stroke-linecap', 'round')
    svg.setAttribute('stroke-linejoin', 'round')
    const p = document.createElementNS(svgNS, 'path')
    p.setAttribute('d', glyphPaths[name])
    svg.append(p)
    return svg
  }

  function makeLink(href, label, glyph = 'arrow', cls = 'link') {
    const a = document.createElement('a')
    if (cls) a.className = cls
    a.href = href
    a.append(label + ' ', makeIcon(glyph, cls ? 16 : 14))
    return a
  }

  const edgesByView = new Map()
  const nodesByView = new Map()
  const allNodes = []
  for (const view of views) {
    const nodes = [...view.querySelectorAll('.node')]
    const byId = new Map(nodes.map(n => [decodeHash(n.hash.slice(1)), n]))
    nodesByView.set(view, byId)
    for (const n of nodes) allNodes.push({ view, id: decodeHash(n.hash.slice(1)), el: n })
    const svg = view.querySelector('svg')
    if (!svg) continue
    const viewEdges = []
    const viasByKey = new Map()
    for (const el of view.querySelectorAll('[data-via]')) {
      const k = el.dataset.via
      const list = viasByKey.get(k)
      if (list) list.push(el)
      else viasByKey.set(k, [el])
    }
    const markerId = svg.querySelector('marker').id
    for (const node of nodes) {
      const nodeId = decodeHash(node.hash.slice(1))
      const inputs = node.dataset.uses.split(' ').filter(Boolean)
      const incoming = []
      for (const id of inputs) {
        const from = byId.get(id)
        if (!from) continue
        const edge = document.createElementNS(svgNS, 'path')
        edge.setAttribute('marker-end', `url(#${markerId})`)
        svg.append(edge)
        const via = viasByKey.get(id + ':' + nodeId) ?? []
        incoming.push({ from, node, edge, via })
      }
      const last = line => line.via.at(-1) ?? line.from
      incoming.sort((a, b) => last(a).compareDocumentPosition(last(b)) & Node.DOCUMENT_POSITION_FOLLOWING ? -1 : 1)
      incoming.forEach((line, i) => {
        const port = (i - (inputs.length - 1) / 2) * Math.min(28, 100 / inputs.length)
        viewEdges.push({ ...line, port })
      })
    }
    edgesByView.set(view, viewEdges)
  }

  const drawnViews = new WeakSet()
  function draw(view) {
    const viewEdges = edgesByView.get(view)
    if (!viewEdges || view.hidden || drawnViews.has(view)) return
    // Batch all layout reads before writing SVG path attributes to avoid layout thrashing.
    const boxes = new Map()
    const measure = el => {
      let b = boxes.get(el)
      if (!b) {
        b = { cx: el.offsetLeft + el.offsetWidth / 2, top: el.offsetTop, bottom: el.offsetTop + el.offsetHeight }
        boxes.set(el, b)
      }
      return b
    }
    for (const { from, node, via } of viewEdges) {
      measure(from)
      measure(node)
      for (const el of via) measure(el)
    }
    for (const { from, node, edge, via, port } of viewEdges) {
      const fb = boxes.get(from)
      let x = fb.cx, y = fb.bottom
      let path = `M${x} ${y}`
      for (const el of [...via, node]) {
        const eb = boxes.get(el)
        const tx = eb.cx + (el === node ? port : 0)
        const ty = eb.top - 2
        const mid = (y + ty) / 2
        path += ` C${x} ${mid} ${tx} ${mid} ${tx} ${ty}`
        x = tx
        y = eb.bottom
        if (el !== node) path += ' V' + y
      }
      edge.setAttribute('d', path)
    }
    drawnViews.add(view)
  }

  function renderInspector(key) {
    const section = document.createElement('section')
    if (key === 'proofs') {
      const h2 = document.createElement('h2')
      h2.textContent = 'All results'
      const p1 = document.createElement('p')
      p1.textContent = 'The map connects theorems across all pillars. An arrow means a result uses an earlier declaration in its type or proof.'
      const p2 = document.createElement('p')
      p2.textContent = 'Use the pillar filter to inspect one subject area with its direct prerequisites, or select a node to trace its proof chain.'
      section.append(h2, p1, p2, makeLink('docs/index.html', 'Browse API docs'))
    } else if (key === 'modules') {
      const h2 = document.createElement('h2')
      h2.textContent = 'Module imports'
      const p = document.createElement('p')
      p.innerHTML = 'Each arrow indicates a direct import within GameTheoryLib. The root module exports reusable theory while worked examples stay behind <code>GameTheoryLib.Examples</code>.'
      section.append(h2, p, makeLink('docs/index.html', 'Browse API docs'))
    } else if (graphData.pillars[key]) {
      const [pillarName, owned] = graphData.pillars[key]
      const ey = document.createElement('div')
      ey.className = 'eyebrow'
      ey.textContent = 'Pillar'
      const h2 = document.createElement('h2')
      h2.textContent = pillarName
      const p = document.createElement('p')
      p.append(`Showing ${owned} result${owned === 1 ? '' : 's'} in `)
      const code = document.createElement('code')
      code.textContent = 'GameTheoryLib.' + pillarName
      p.append(code, ' together with direct prerequisites from other pillars.')
      section.append(ey, h2, p, makeLink('#proofs', 'Show all pillars'))
    } else if (graphData.nodes[key]) {
      const [kind, title, summary, docHref, srcHref, deps, usedBy] = graphData.nodes[key]
      const isModule = kind === 'Module'
      const ey = document.createElement('div')
      ey.className = 'eyebrow'
      ey.textContent = kind
      const h2 = document.createElement('h2')
      h2.textContent = title
      const p = document.createElement('p')
      p.textContent = summary
      section.append(
        ey,
        h2,
        p,
        makeLink(docHref, isModule ? 'Open module in docs' : 'Read in API docs'),
        makeLink(srcHref, 'GitHub source', 'north'),
      )
      for (const [heading, ids] of [[isModule ? 'Imports' : 'Depends on', deps], [isModule ? 'Imported by' : 'Used by', usedBy]]) {
        const h4 = document.createElement('h4')
        h4.textContent = heading
        section.append(h4)
        if (!ids.length) {
          const none = document.createElement('p')
          none.textContent = 'None in the catalog.'
          section.append(none)
        } else {
          for (const depId of ids) {
            const dep = graphData.nodes[depId]
            if (!dep) continue
            section.append(makeLink('#' + depId, dep[1], 'arrow', ''))
          }
        }
      }
    }
    inspector.replaceChildren(section)
  }

  function renderLocalView(key) {
    const entry = graphData.nodes[key]
    if (!entry) return
    const [kind, title, , , , deps, usedBy] = entry
    const isModule = kind === 'Module'
    const makeGroup = (heading, ids) => {
      const box = document.createElement('div')
      const h4 = document.createElement('h4')
      h4.textContent = heading
      box.append(h4)
      if (!ids.length) {
        const none = document.createElement('p')
        none.textContent = 'None in the catalog.'
        box.append(none)
      } else {
        for (const depId of ids) {
          const dep = graphData.nodes[depId]
          if (!dep) continue
          const a = document.createElement('a')
          a.href = '#' + depId
          a.textContent = dep[1]
          box.append(a)
        }
      }
      return box
    }
    const center = document.createElement('strong')
    center.textContent = title
    localView.replaceChildren(
      makeGroup(isModule ? 'Imports' : 'Depends on', deps),
      center,
      makeGroup(isModule ? 'Imported by' : 'Used by', usedBy),
    )
  }

  let activePillar = 'proofs'
  let activeView = null

  function selectNode() {
    let id = decodeHash(location.hash.slice(1))
    if (id === 'proofs' || graphData.pillars[id]) activePillar = id
    if (small.matches && (!id || id === 'proofs' || graphData.pillars[id])) id = defaultNode
    const key = (id === 'proofs' || id === 'modules' || graphData.pillars[id] || graphData.nodes[id]) ? id : 'proofs'

    const preferredView = views.find(v => v.dataset.view === activePillar)
    let node = preferredView ? nodesByView.get(preferredView)?.get(key) ?? null : null
    let nodeView = node ? preferredView : null
    if (!node) {
      const found = allNodes.find(entry => entry.id === key)
      if (found) { node = found.el; nodeView = found.view }
    }

    const overview = nodeView ?? views.find(v => v.dataset.view === key)
    const isGraphOverview = overview && overview.dataset.view !== 'modules'
    const view = !overview || (small.matches && isGraphOverview) ? localView : overview

    for (const v of views) v.hidden = view !== v
    activeView = view
    renderInspector(key)

    for (const a of links) a.classList.toggle('active', a.hash === (view.dataset.view === 'modules' ? '#modules' : '#proofs'))
    if (pillar) {
      pillar.value = view.dataset.view.startsWith('pillar-') ? view.dataset.view : 'proofs'
      pillar.hidden = view.dataset.view === 'modules'
    }
    focus.value = key.startsWith('module') || key === 'modules' || key.startsWith('pillar-') ? 'proofs' : key

    // Trace prerequisites within the currently active view.
    const trace = new Set(node ? [node] : [])
    const activeEdges = edgesByView.get(view) ?? []
    for (let i = activeEdges.length - 1; i >= 0; i--) {
      const { from, node: to, edge } = activeEdges[i]
      const onPath = trace.has(to)
      edge.classList.toggle('traced', onPath)
      edge.classList.toggle('active', from === node || to === node)
      if (onPath) trace.add(from)
    }
    for (const { view: v, el } of allNodes) {
      const isSelected = v === view && el === node
      const isTraced = v === view && trace.has(el)
      el.classList.toggle('selected', isSelected)
      el.classList.toggle('traced', isTraced)
    }

    if (view === localView) renderLocalView(key)
    else draw(view)

    if (node && view !== localView) {
      const pane = area.querySelector('.map')
      pane.scrollLeft = node.offsetLeft - (pane.clientWidth - node.offsetWidth) / 2
    }
  }

  if (pillar) pillar.addEventListener('change', () => { location.hash = encodeURIComponent(pillar.value) })
  focus.addEventListener('change', () => { location.hash = encodeURIComponent(focus.value) })
  window.addEventListener('hashchange', () => {
    selectNode()
    if (matchMedia('(max-width: 1150px)').matches) {
      document.querySelector('.map-tools').scrollIntoView({ block: 'nearest' })
    }
  })
  small.addEventListener('change', selectNode)
  new ResizeObserver(() => {
    for (const v of views) drawnViews.delete(v)
    if (activeView && activeView !== localView) draw(activeView)
  }).observe(area)
  selectNode()
}
