{
  const area = document.querySelector('.map-area')
  const mapEl = area.querySelector('.map')
  const inspector = area.querySelector('.inspector')
  const pillar = document.querySelector('#pillar')
  const focus = document.querySelector('#focus')
  const zoomInBtn = document.querySelector('#zoom-in')
  const zoomOutBtn = document.querySelector('#zoom-out')
  const zoomFitBtn = document.querySelector('#zoom-fit')
  const zoomTools = document.querySelector('.zoom-tools')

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
  const links = [...document.querySelectorAll('.graph-bar .switch a')]
  const small = matchMedia('(max-width: 800px)')
  const defaultNode = area.dataset.default || 'modules'
  const decodeHash = h => { try { return decodeURIComponent(h) } catch { return h } }
  const svgNS = 'http://www.w3.org/2000/svg'
  const glyphPaths = {
    arrow: 'M4 12h16m-7-7 7 7-7 7',
    north: 'M5 19 19 5M6 5h13v13',
    close: 'M5 5l14 14m0-14L5 19',
  }

  function makeIcon(name, size = 16) {
    const svg = document.createElementNS(svgNS, 'svg')
    if (name === 'north') svg.setAttribute('class', 'ext')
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

  function makeLink(href, label, glyph = 'arrow', cls = 'link', newTab = false) {
    const a = document.createElement('a')
    if (cls) a.className = cls
    a.href = href
    if (newTab) {
      a.target = '_blank'
      a.rel = 'noopener'
    }
    a.append(label + ' ', makeIcon(glyph, cls ? 15 : 14))
    return a
  }

  const edgesByView = new Map()
  const nodesByView = new Map()
  const allNodes = []

  function indexView(view) {
    const nodes = [...view.querySelectorAll('.node')]
    const positions = new Map(nodes.map((n, i) => [n, i]))
    const byId = new Map(nodes.map(n => [decodeHash(n.hash.slice(1)), n]))
    nodesByView.set(view, byId)
    const svg = view.querySelector('svg')
    if (!svg) return
    const viewEdges = []
    const viasByKey = new Map()
    for (const el of view.querySelectorAll('[data-via]')) {
      const k = el.dataset.via
      const list = viasByKey.get(k)
      if (list) list.push(el)
      else viasByKey.set(k, [el])
    }
    const markerId = svg.querySelector('marker').id
    for (const [index, node] of nodes.entries()) {
      const inputs = (node.dataset.uses || '').split(' ').filter(Boolean)
      const incoming = []
      for (const id of inputs) {
        const from = byId.get(id)
        if (!from) continue
        const edge = document.createElementNS(svgNS, 'path')
        edge.setAttribute('marker-end', `url(#${markerId})`)
        svg.append(edge)
        const via = viasByKey.get(positions.get(from) + ':' + index) ?? []
        incoming.push({ from, node, edge, via })
      }
      const last = line => line.via.at(-1) ?? line.from
      incoming.sort((a, b) => last(a).compareDocumentPosition(last(b)) & Node.DOCUMENT_POSITION_FOLLOWING ? -1 : 1)
      incoming.forEach((line, i) => {
        const port = (i - (inputs.length - 1) / 2) * Math.min(24, 90 / inputs.length)
        viewEdges.push({ ...line, port })
      })
    }
    edgesByView.set(view, viewEdges)
  }

  for (const view of views) {
    if (view === localView) continue
    indexView(view)
    for (const [id, el] of nodesByView.get(view) ?? []) {
      allNodes.push({ view, id, el })
    }
  }

  const drawnViews = new WeakSet()
  function draw(view) {
    const viewEdges = edgesByView.get(view)
    const diagram = view.querySelector('.diagram')
    const svg = diagram?.querySelector('svg')
    if (!diagram || !svg || !viewEdges || view.hidden || drawnViews.has(view)) return
    svg.setAttribute('width', String(diagram.scrollWidth))
    svg.setAttribute('height', String(diagram.scrollHeight))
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

  // Pan & zoom state for the active diagram on desktop
  let activeView = null
  let scale = 1
  let tx = 0
  let ty = 0
  let exactFitted = false

  function activeDiagram() {
    if (!activeView || small.matches) return null
    return activeView.querySelector('.diagram')
  }

  function applyTransform() {
    const diagram = activeDiagram()
    if (!diagram) return
    diagram.style.transform = `translate(${tx.toFixed(1)}px, ${ty.toFixed(1)}px) scale(${scale.toFixed(4)})`
    if (zoomFitBtn) zoomFitBtn.textContent = `${Math.round(scale * 100)}%`
  }

  function fitView(view, exact = false) {
    if (small.matches) return
    const diagram = view?.querySelector('.diagram')
    if (!diagram) return
    const vw = mapEl.clientWidth
    const vh = mapEl.clientHeight
    const dw = diagram.scrollWidth
    const dh = diagram.scrollHeight
    if (!vw || !vh || !dw || !dh) return
    const reserveRight = (!inspector.hidden && vw > 720) ? Math.min(356, vw * 0.34) : 0
    const availW = Math.max(240, vw - reserveRight)
    const fit = Math.min(1, (availW - 32) / dw, (vh - 32) / dh)
    const minReadable = 0.36
    scale = (exact || fit >= minReadable) ? Math.max(0.06, fit) : minReadable
    exactFitted = exact || fit >= minReadable
    tx = (availW - dw * scale) / 2
    ty = Math.max(16, (vh - dh * scale) / 2)
    applyTransform()
  }

  function centerOnNode(view, node) {
    if (small.matches || !node) return
    const diagram = view?.querySelector('.diagram')
    if (!diagram) return
    const vw = mapEl.clientWidth
    const vh = mapEl.clientHeight
    const reserveRight = (!inspector.hidden && vw > 720) ? Math.min(356, vw * 0.34) : 0
    const availW = Math.max(240, vw - reserveRight)
    scale = Math.min(1, Math.max(scale, 0.85))
    exactFitted = false
    const cx = node.offsetLeft + node.offsetWidth / 2
    const cy = node.offsetTop + node.offsetHeight / 2
    tx = availW / 2 - cx * scale
    ty = vh / 2 - cy * scale
    applyTransform()
  }

  function zoomAt(factor, cx, cy) {
    const diagram = activeDiagram()
    if (!diagram) return
    const next = Math.min(2, Math.max(0.06, scale * factor))
    const ratio = next / scale
    tx = cx - (cx - tx) * ratio
    ty = cy - (cy - ty) * ratio
    scale = next
    exactFitted = false
    applyTransform()
  }

  // Pointer drag-to-pan without interfering with node clicks
  let pointerDown = false
  let dragging = false
  let suppressClick = false
  let startX = 0
  let startY = 0
  let startTx = 0
  let startTy = 0

  mapEl.addEventListener('pointerdown', e => {
    if (small.matches || e.button !== 0 || !activeDiagram()) return
    pointerDown = true
    dragging = false
    startX = e.clientX
    startY = e.clientY
    startTx = tx
    startTy = ty
  })
  window.addEventListener('pointermove', e => {
    if (!pointerDown) return
    const dx = e.clientX - startX
    const dy = e.clientY - startY
    if (!dragging && Math.hypot(dx, dy) > 5) {
      dragging = true
      mapEl.classList.add('panning')
    }
    if (dragging) {
      tx = startTx + dx
      ty = startTy + dy
      applyTransform()
    }
  })
  window.addEventListener('pointerup', () => {
    if (!pointerDown) return
    pointerDown = false
    if (dragging) {
      dragging = false
      suppressClick = true
      mapEl.classList.remove('panning')
      setTimeout(() => { suppressClick = false }, 0)
    }
  })
  mapEl.addEventListener('click', e => {
    if (suppressClick) {
      e.preventDefault()
      e.stopPropagation()
      suppressClick = false
      return
    }
    if (!e.target.closest('.node') && !inspector.hidden && !small.matches) {
      hideInspector()
    }
  }, true)
  mapEl.addEventListener('dblclick', e => {
    if (small.matches || e.target.closest('.node') || !activeDiagram()) return
    const rect = mapEl.getBoundingClientRect()
    zoomAt(1.35, e.clientX - rect.left, e.clientY - rect.top)
  })
  mapEl.addEventListener('wheel', e => {
    if (small.matches || !activeDiagram()) return
    e.preventDefault()
    const rect = mapEl.getBoundingClientRect()
    const step = e.ctrlKey ? 1.08 : 1.14
    const factor = e.deltaY < 0 ? step : 1 / step
    zoomAt(factor, e.clientX - rect.left, e.clientY - rect.top)
  }, { passive: false })

  zoomInBtn?.addEventListener('click', () => zoomAt(1.28, mapEl.clientWidth / 2, mapEl.clientHeight / 2))
  zoomOutBtn?.addEventListener('click', () => zoomAt(1 / 1.28, mapEl.clientWidth / 2, mapEl.clientHeight / 2))
  zoomFitBtn?.addEventListener('click', () => fitView(activeView, true))

  function hideInspector() {
    inspector.hidden = true
    inspector.replaceChildren()
  }

  function renderInspector(key) {
    const entry = graphData.nodes[key]
    if (!entry) {
      hideInspector()
      return
    }
    const [kind, title, summary, docHref, srcHref, deps, usedBy] = entry
    const isModule = kind === 'Module'
    const section = document.createElement('section')

    const header = document.createElement('div')
    header.className = 'inspector-head'
    const ey = document.createElement('div')
    ey.className = 'eyebrow'
    ey.textContent = kind
    const closeBtn = document.createElement('button')
    closeBtn.type = 'button'
    closeBtn.className = 'inspector-close'
    closeBtn.setAttribute('aria-label', 'Close details')
    closeBtn.append(makeIcon('close', 18))
    closeBtn.addEventListener('click', hideInspector)
    header.append(ey, closeBtn)

    const h2 = document.createElement('h2')
    h2.textContent = title
    const p = document.createElement('p')
    p.textContent = summary
    const actions = document.createElement('div')
    actions.className = 'inspector-actions'
    actions.append(
      makeLink(docHref, isModule ? 'Open module in docs' : 'Read in API docs', 'north', 'link', true),
      makeLink(srcHref, 'GitHub source', 'north', 'link', true),
    )
    if (!isModule && activeView !== localView && !small.matches) {
      const isolate = document.createElement('button')
      isolate.type = 'button'
      isolate.className = 'link isolate-btn'
      isolate.textContent = 'Isolate proof chain'
      isolate.addEventListener('click', () => showProofCone(key))
      actions.append(isolate)
    }

    section.append(header, h2, p, actions)
    for (const [heading, ids] of [[isModule ? 'Imports' : 'Depends on', deps], [isModule ? 'Imported by' : 'Used by', usedBy]]) {
      if (!ids.length) continue
      const h4 = document.createElement('h4')
      h4.textContent = heading
      section.append(h4)
      const list = document.createElement('div')
      list.className = 'inspector-list'
      for (const depId of ids) {
        const dep = graphData.nodes[depId]
        if (!dep) continue
        list.append(makeLink('#' + depId, dep[1], 'arrow', ''))
      }
      section.append(list)
    }
    inspector.replaceChildren(section)
    inspector.hidden = false
  }

  function buildProofConeDiagram(key) {
    const subIds = new Set([key])
    const queue = [key]
    while (queue.length) {
      const cur = queue.shift()
      const deps = graphData.nodes[cur]?.[5] ?? []
      for (const dep of deps) {
        if (graphData.nodes[dep] && !subIds.has(dep)) {
          subIds.add(dep)
          queue.push(dep)
        }
      }
    }
    for (const u of graphData.nodes[key]?.[6] ?? []) {
      if (graphData.nodes[u]) subIds.add(u)
    }

    const parents = id => (graphData.nodes[id]?.[5] ?? []).filter(p => subIds.has(p))
    const levels = new Map()
    const ancestors = new Map()
    function depth(id) {
      if (!levels.has(id)) {
        const ps = parents(id)
        levels.set(id, 1 + Math.max(-1, ...ps.map(depth)))
        ancestors.set(id, new Set(ps.flatMap(p => [p, ...ancestors.get(p)])))
      }
      return levels.get(id)
    }
    const rows = []
    for (const id of subIds) (rows[depth(id)] ??= []).push(id)
    const uses = id => parents(id).filter(p => !parents(id).some(q => ancestors.get(q).has(p)))

    const diag = document.createElement('div')
    diag.className = 'diagram'
    const svg = document.createElementNS(svgNS, 'svg')
    svg.setAttribute('aria-hidden', 'true')
    const defs = document.createElementNS(svgNS, 'defs')
    const marker = document.createElementNS(svgNS, 'marker')
    marker.id = 'tip-local'
    marker.setAttribute('markerWidth', '7')
    marker.setAttribute('markerHeight', '7')
    marker.setAttribute('refX', '6')
    marker.setAttribute('refY', '3')
    marker.setAttribute('orient', 'auto')
    const mp = document.createElementNS(svgNS, 'path')
    mp.setAttribute('fill', 'context-stroke')
    mp.setAttribute('d', 'M0 0 6 3 0 6Z')
    marker.append(mp)
    defs.append(marker)
    svg.append(defs)
    diag.append(svg)

    for (const row of rows) {
      const rank = document.createElement('div')
      rank.className = 'rank'
      for (const id of row) {
        const entry = graphData.nodes[id]
        const a = document.createElement('a')
        a.className = 'node'
        a.href = '#' + id
        a.dataset.uses = uses(id).join(' ')
        const smallTag = document.createElement('small')
        smallTag.textContent = entry[0]
        a.append(smallTag, document.createTextNode(entry[1]))
        rank.append(a)
      }
      diag.append(rank)
    }

    localView.replaceChildren(diag)
    drawnViews.delete(localView)
    indexView(localView)
  }

  function renderLocalMobile(key) {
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

  function highlightTrace(view, node) {
    const trace = new Set(node ? [node] : [])
    const activeEdges = edgesByView.get(view) ?? []
    for (let i = activeEdges.length - 1; i >= 0; i--) {
      const { from, node: to, edge } = activeEdges[i]
      const onPath = trace.has(to)
      edge.classList.toggle('traced', onPath)
      edge.classList.toggle('active', from === node || to === node)
      if (onPath) trace.add(from)
    }
    for (const el of (nodesByView.get(view)?.values() ?? [])) {
      el.classList.toggle('selected', el === node)
      el.classList.toggle('traced', trace.has(el))
    }
  }

  function showProofCone(key) {
    buildProofConeDiagram(key)
    for (const v of views) v.hidden = v !== localView
    activeView = localView
    const node = nodesByView.get(localView)?.get(key) ?? null
    highlightTrace(localView, node)
    draw(localView)
    renderInspector(key)
    fitView(localView, true)
  }

  let activePillar = 'proofs'

  function selectNode() {
    let id = decodeHash(location.hash.slice(1))
    if (!id) id = small.matches ? defaultNode : 'modules'
    if (id === 'proofs' || graphData.pillars[id]) activePillar = id
    if (small.matches && (id === 'proofs' || graphData.pillars[id])) id = defaultNode
    const key = (id === 'proofs' || id === 'modules' || graphData.pillars[id] || graphData.nodes[id]) ? id : 'modules'

    const isNode = Boolean(graphData.nodes[key])
    const isModuleNode = isNode && graphData.nodes[key][0] === 'Module'

    let view = null
    let node = null

    if (small.matches) {
      if (key === 'modules') {
        view = views.find(v => v.dataset.view === 'modules')
      } else {
        view = localView
      }
    } else if (key === 'modules' || key === 'proofs' || graphData.pillars[key]) {
      view = views.find(v => v.dataset.view === key)
    } else if (isModuleNode) {
      view = views.find(v => v.dataset.view === 'modules')
      node = nodesByView.get(view)?.get(key) ?? null
    } else if (isNode) {
      // If currently browsing a focused pillar that contains this theorem, stay in that pillar;
      // otherwise show the focused proof-chain DAG so it fits cleanly on one screen.
      const stayingInPillar = activeView && activeView.dataset.view.startsWith('pillar-')
        && nodesByView.get(activeView)?.has(key)
      if (stayingInPillar) {
        view = activeView
        node = nodesByView.get(view).get(key)
      } else {
        view = localView
        buildProofConeDiagram(key)
        node = nodesByView.get(localView)?.get(key) ?? null
      }
    }

    if (!view) view = views.find(v => v.dataset.view === 'modules')

    for (const v of views) v.hidden = view !== v
    activeView = view

    const inModules = view.dataset.view === 'modules'
    for (const a of links) a.classList.toggle('active', a.hash === (inModules ? '#modules' : '#proofs'))
    if (pillar) {
      pillar.value = view.dataset.view.startsWith('pillar-') ? view.dataset.view : 'proofs'
      pillar.hidden = inModules
    }
    if (focus) {
      focus.value = (!isNode || isModuleNode) ? 'modules' : key
    }
    if (zoomTools) {
      zoomTools.hidden = small.matches
    }

    if (small.matches && view === localView) {
      renderLocalMobile(key)
      renderInspector(key)
    } else {
      highlightTrace(view, node)
      draw(view)
      if (isNode) renderInspector(key)
      else hideInspector()
      if (view === localView) {
        fitView(view, true)
      } else if (node) {
        if (view.querySelector('.diagram').scrollWidth > mapEl.clientWidth * 1.5) {
          centerOnNode(view, node)
        } else {
          fitView(view, true)
        }
      } else {
        fitView(view, false)
      }
    }
  }

  if (pillar) pillar.addEventListener('change', () => { location.hash = encodeURIComponent(pillar.value) })
  if (focus) focus.addEventListener('change', () => { location.hash = encodeURIComponent(focus.value) })
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && !inspector.hidden) hideInspector()
  })
  window.addEventListener('hashchange', selectNode)
  small.addEventListener('change', selectNode)
  new ResizeObserver(() => {
    if (!activeView || small.matches) return
    drawnViews.delete(activeView)
    draw(activeView)
    fitView(activeView, exactFitted)
  }).observe(mapEl)

  selectNode()
}
