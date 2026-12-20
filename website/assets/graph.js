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
  const modulesView = views.find(v => v.dataset.view === 'modules')
  const localView = views.find(v => v.dataset.view === 'local')
  const links = [...document.querySelectorAll('.graph-bar .switch a')]
  const small = matchMedia('(max-width: 820px)')
  const defaultNode = area.dataset.default || 'modules'
  const decodeHash = h => { try { return decodeURIComponent(h) } catch { return h } }
  const svgNS = 'http://www.w3.org/2000/svg'
  const arch = graphData.arch
  const glyphPaths = {
    arrow: 'M4 12h16m-7-7 7 7-7 7',
    back: 'M20 12H4m7-7-7 7 7 7',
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

  function countLabel(n, singular) {
    return `${n} ${singular}${n === 1 ? '' : 's'}`
  }

  const edgesByView = new Map()
  const nodesByView = new Map()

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
    const markerId = svg.querySelector('marker')?.id
    for (const [index, node] of nodes.entries()) {
      const inputs = (node.dataset.uses || '').split(' ').filter(Boolean)
      const incoming = []
      for (const id of inputs) {
        const from = byId.get(id)
        if (!from) continue
        const edge = document.createElementNS(svgNS, 'path')
        if (markerId) edge.setAttribute('marker-end', `url(#${markerId})`)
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
    if (view === localView || view === modulesView) continue
    indexView(view)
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

  // Pan & zoom state for desktop proof diagrams
  let activeView = null
  let scale = 1
  let tx = 0
  let ty = 0
  let exactFitted = false

  // Lightweight zoom state for drilled-in pillar DAGs (keeps 100% when fitting, auto-fits wide pillars)
  const dagZoom = {
    canvas: null,
    viewport: null,
    scale: 1,
    fitScale: 1,
    baseW: 0,
    baseH: 0,
  }

  function applyDagZoom(nextScale) {
    if (!dagZoom.canvas || !dagZoom.viewport) return
    dagZoom.scale = Math.min(1.6, Math.max(0.45, nextScale))
    dagZoom.canvas.style.transform = `scale(${dagZoom.scale.toFixed(4)})`
    dagZoom.viewport.style.width = `${Math.ceil(dagZoom.baseW * dagZoom.scale)}px`
    dagZoom.viewport.style.height = `${Math.ceil(dagZoom.baseH * dagZoom.scale)}px`
    if (zoomFitBtn) zoomFitBtn.textContent = `${Math.round(dagZoom.scale * 100)}%`
  }

  function fitDagZoom() {
    if (!dagZoom.canvas || !dagZoom.viewport) return
    dagZoom.canvas.style.transform = 'none'
    dagZoom.viewport.style.width = ''
    dagZoom.viewport.style.height = ''
    dagZoom.baseW = dagZoom.canvas.scrollWidth
    dagZoom.baseH = dagZoom.canvas.scrollHeight
    const availW = Math.max(320, mapEl.clientWidth - 48)
    dagZoom.fitScale = dagZoom.baseW > availW ? Math.max(0.55, availW / dagZoom.baseW) : 1
    applyDagZoom(dagZoom.fitScale)
  }

  function activeDiagram() {
    if (!activeView || activeView === modulesView || small.matches) return null
    return activeView.querySelector('.diagram')
  }

  function applyTransform() {
    const diagram = activeDiagram()
    if (!diagram) return
    diagram.style.transform = `translate(${tx.toFixed(1)}px, ${ty.toFixed(1)}px) scale(${scale.toFixed(4)})`
    if (zoomFitBtn) zoomFitBtn.textContent = `${Math.round(scale * 100)}%`
  }

  function fitView(view, exact = false) {
    if (small.matches || view === modulesView) return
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
    if (small.matches || !node || view === modulesView) return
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

  // Pointer drag-to-pan without interfering with node clicks (proofs & local views)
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
    const interactive = e.target.closest('.node, .mod-card, .ext-chip, .pillar-card, .arch-edge-badge, .arch-bar button, .arch-bar a')
    if (!interactive && !inspector.hidden && !small.matches) {
      dismissInspector()
    }
  }, true)
  mapEl.addEventListener('dblclick', e => {
    if (small.matches || e.target.closest('.node') || !activeDiagram()) return
    const rect = mapEl.getBoundingClientRect()
    zoomAt(1.35, e.clientX - rect.left, e.clientY - rect.top)
  })
  mapEl.addEventListener('wheel', e => {
    if (small.matches) return
    if (activeView === modulesView && archState.pillar && e.ctrlKey && dagZoom.canvas) {
      e.preventDefault()
      applyDagZoom(dagZoom.scale * (e.deltaY < 0 ? 1.1 : 1 / 1.1))
      return
    }
    if (!activeDiagram()) return
    e.preventDefault()
    const rect = mapEl.getBoundingClientRect()
    const step = e.ctrlKey ? 1.08 : 1.14
    const factor = e.deltaY < 0 ? step : 1 / step
    zoomAt(factor, e.clientX - rect.left, e.clientY - rect.top)
  }, { passive: false })

  zoomInBtn?.addEventListener('click', () => {
    if (activeView === modulesView && archState.pillar && dagZoom.canvas) {
      applyDagZoom(dagZoom.scale * 1.18)
      return
    }
    zoomAt(1.28, mapEl.clientWidth / 2, mapEl.clientHeight / 2)
  })
  zoomOutBtn?.addEventListener('click', () => {
    if (activeView === modulesView && archState.pillar && dagZoom.canvas) {
      applyDagZoom(dagZoom.scale / 1.18)
      return
    }
    zoomAt(1 / 1.28, mapEl.clientWidth / 2, mapEl.clientHeight / 2)
  })
  zoomFitBtn?.addEventListener('click', () => {
    if (activeView === modulesView && archState.pillar && dagZoom.canvas) {
      fitDagZoom()
      return
    }
    fitView(activeView, true)
  })

  // =====================================================================
  // Module Architecture Explorer (#modules, #modules/<Pillar>, #module-*)
  // =====================================================================
  const archState = {
    pillar: null,
    selectedMod: null,
    selectedEdge: null,
    drawFn: null,
    applySelection: null,
  }

  const archPillarById = new Map((arch?.pillars ?? []).map(p => [p.id, p]))
  const layerNames = ['Foundations', 'Core theory', 'Dynamic, extensive & repeated', 'Higher layers']

  function clearArchHighlights() {
    archState.selectedEdge = null
    if (archState.applySelection) archState.applySelection(null)
    modulesView?.querySelectorAll('.edge-active, .edge-hover, .pillar-highlight, .pillar-hover, .mod-selected').forEach(el => {
      el.classList.remove('edge-active', 'edge-hover', 'pillar-highlight', 'pillar-hover', 'mod-selected')
    })
    modulesView?.querySelectorAll('.arch-edge').forEach(path => {
      path.setAttribute('marker-end', 'url(#arch-tip)')
    })
  }

  function hideInspector() {
    inspector.hidden = true
    inspector.replaceChildren()
  }

  function dismissInspector() {
    hideInspector()
    clearArchHighlights()
    if (activeView === modulesView) {
      archState.selectedMod = null
      if (decodeHash(location.hash.slice(1)).startsWith('module-')) {
        history.replaceState(null, '', archState.pillar ? '#modules/' + encodeURIComponent(archState.pillar) : '#modules')
      }
    }
  }

  // Constant-size crisp dart arrowhead; refX sits inside the triangle so thick strokes never poke past the sharp tip
  function makeSvgMarker(defs, id, color) {
    const m = document.createElementNS(svgNS, 'marker')
    m.id = id
    m.setAttribute('markerUnits', 'userSpaceOnUse')
    m.setAttribute('markerWidth', '10')
    m.setAttribute('markerHeight', '8')
    m.setAttribute('refX', '6.5')
    m.setAttribute('refY', '4')
    m.setAttribute('viewBox', '0 0 10 8')
    m.setAttribute('orient', 'auto')
    const p = document.createElementNS(svgNS, 'path')
    p.setAttribute('d', 'M0.5 0.8 L9 4 L0.5 7.2 L2.2 4 Z')
    p.setAttribute('fill', color)
    m.append(p)
    defs.append(m)
  }

  function renderBridgeInspector(edge) {
    const fromP = archPillarById.get(edge.from)
    const toP = archPillarById.get(edge.to)
    const section = document.createElement('section')

    const header = document.createElement('div')
    header.className = 'inspector-head'
    const ey = document.createElement('div')
    ey.className = 'eyebrow'
    ey.textContent = 'Cross-pillar imports'
    const closeBtn = document.createElement('button')
    closeBtn.type = 'button'
    closeBtn.className = 'inspector-close'
    closeBtn.setAttribute('aria-label', 'Close details')
    closeBtn.append(makeIcon('close', 18))
    closeBtn.addEventListener('click', dismissInspector)
    header.append(ey, closeBtn)

    const h2 = document.createElement('h2')
    h2.textContent = `${fromP?.title ?? edge.from} → ${toP?.title ?? edge.to}`
    const p = document.createElement('p')
    p.textContent = `${countLabel(edge.pairs.length, 'direct module import')} bridging ${edge.from} into ${edge.to}.`

    const actions = document.createElement('div')
    actions.className = 'inspector-actions'
    actions.append(
      makeLink('#modules/' + encodeURIComponent(edge.to), `Explore ${toP?.title ?? edge.to} DAG`, 'arrow', 'link', false),
      makeLink('#modules/' + encodeURIComponent(edge.from), `Explore ${fromP?.title ?? edge.from} DAG`, 'arrow', 'link', false),
    )

    const h4 = document.createElement('h4')
    h4.textContent = 'Bridging modules'
    const list = document.createElement('div')
    list.className = 'bridge-list'
    for (const [srcId, dstId] of edge.pairs) {
      const srcM = arch.meta[srcId]
      const dstM = arch.meta[dstId]
      const row = document.createElement('div')
      row.className = 'bridge-row'
      const a1 = document.createElement('a')
      a1.href = '#' + srcId
      a1.textContent = srcM?.shortName ?? srcId
      const sep = document.createElement('span')
      sep.className = 'bridge-arrow'
      sep.textContent = '→'
      const a2 = document.createElement('a')
      a2.href = '#' + dstId
      a2.textContent = dstM?.shortName ?? dstId
      row.append(a1, sep, a2)
      list.append(row)
    }

    section.append(header, h2, p, actions, h4, list)
    inspector.replaceChildren(section)
    inspector.hidden = false
    if (small.matches) inspector.scrollIntoView({ behavior: 'smooth', block: 'nearest' })
  }

  function renderArchOverview() {
    modulesView.replaceChildren()
    archState.applySelection = null
    dagZoom.canvas = null
    dagZoom.viewport = null

    const totalTheory = arch.pillars.reduce((n, p) => n + p.modules.length, 0)
    const totalCross = arch.crossEdges.reduce((n, e) => n + e.pairs.length, 0)

    const bar = document.createElement('div')
    bar.className = 'arch-bar'
    const left = document.createElement('div')
    left.className = 'arch-bar-left'
    const crumb = document.createElement('span')
    crumb.className = 'arch-crumb'
    crumb.textContent = 'Module architecture'
    const stats = document.createElement('span')
    stats.className = 'arch-stats'
    stats.textContent = `${totalTheory} theory modules · ${arch.pillars.length} pillars · ${totalCross} cross-pillar imports`
    left.append(crumb, stats)

    const right = document.createElement('div')
    right.className = 'arch-bar-right'
    const switcher = document.createElement('div')
    switcher.className = 'pillar-pills'
    const overviewPill = document.createElement('a')
    overviewPill.href = '#modules'
    overviewPill.className = 'pillar-pill active'
    overviewPill.textContent = 'Overview'
    switcher.append(overviewPill)
    for (const p of arch.pillars) {
      const a = document.createElement('a')
      a.href = '#modules/' + encodeURIComponent(p.id)
      a.className = 'pillar-pill'
      a.style.setProperty('--pillar-accent', p.color)
      a.textContent = p.id
      switcher.append(a)
    }
    const proofJump = makeLink('#proofs', 'Proofs', 'arrow', 'arch-proof-jump', false)
    right.append(switcher, proofJump)
    bar.append(left, right)

    const stage = document.createElement('div')
    stage.className = 'arch-stage'
    const canvas = document.createElement('div')
    canvas.className = 'arch-canvas'

    const svg = document.createElementNS(svgNS, 'svg')
    svg.className.baseVal = 'arch-svg'
    svg.setAttribute('aria-hidden', 'true')
    const defs = document.createElementNS(svgNS, 'defs')
    makeSvgMarker(defs, 'arch-tip', '#8e7c96')
    makeSvgMarker(defs, 'arch-tip-active', '#9c1963')
    svg.append(defs)
    const edgeLayer = document.createElementNS(svgNS, 'g')
    svg.append(edgeLayer)
    canvas.append(svg)

    const badgeLayer = document.createElement('div')
    badgeLayer.className = 'arch-badges'
    canvas.append(badgeLayer)

    const layersWrap = document.createElement('div')
    layersWrap.className = 'arch-layers'

    const byLayer = new Map()
    for (const p of arch.pillars) {
      if (!byLayer.has(p.layer)) byLayer.set(p.layer, [])
      byLayer.get(p.layer).push(p)
    }
    const cardByPillar = new Map()

    for (const layerIdx of [...byLayer.keys()].sort((a, b) => a - b)) {
      const row = document.createElement('section')
      row.className = 'arch-layer'
      const tag = document.createElement('div')
      tag.className = 'arch-layer-label'
      tag.innerHTML = `<strong>L${layerIdx}</strong> ${layerNames[layerIdx] ?? 'Extensions'}`
      const grid = document.createElement('div')
      grid.className = 'arch-layer-cards'

      for (const p of byLayer.get(layerIdx)) {
        const card = document.createElement('article')
        card.className = 'pillar-card'
        card.dataset.pillar = p.id
        card.style.setProperty('--pillar-accent', p.color)

        const top = document.createElement('div')
        top.className = 'pillar-card-head'
        const titleLink = document.createElement('a')
        titleLink.className = 'pillar-card-title'
        titleLink.href = '#modules/' + encodeURIComponent(p.id)
        titleLink.textContent = p.title
        const countBadge = document.createElement('span')
        countBadge.className = 'pillar-card-count'
        countBadge.textContent = `${p.modules.length} modules`
        top.append(titleLink, countBadge)

        const summary = document.createElement('p')
        summary.className = 'pillar-card-summary'
        summary.textContent = p.summary

        const chips = document.createElement('div')
        chips.className = 'pillar-card-chips'
        const previewMods = p.modules.slice(0, 3)
        for (const modId of previewMods) {
          const m = arch.meta[modId]
          const chip = document.createElement('a')
          chip.className = 'pillar-mod-chip'
          chip.href = '#' + modId
          chip.textContent = m.shortLabel || m.label
          chip.title = `${m.name} (${countLabel(m.defs, 'def')} · ${countLabel(m.theorems, 'thm')})`
          chips.append(chip)
        }
        if (p.modules.length > previewMods.length) {
          const more = document.createElement('a')
          more.className = 'pillar-mod-chip more'
          more.href = '#modules/' + encodeURIComponent(p.id)
          more.textContent = `+${p.modules.length - previewMods.length} more`
          chips.append(more)
        }

        const foot = document.createElement('div')
        foot.className = 'pillar-card-foot'
        const metaTxt = document.createElement('span')
        metaTxt.textContent = `${countLabel(p.defs, 'def')} · ${countLabel(p.theorems, 'thm')}`
        const openBtn = makeLink('#modules/' + encodeURIComponent(p.id), 'Explore DAG', 'arrow', 'pillar-open', false)
        foot.append(metaTxt, openBtn)

        const incomingCross = arch.crossEdges.filter(e => e.to === p.id)
        if (incomingCross.length) {
          const mobImports = document.createElement('div')
          mobImports.className = 'pillar-mobile-imports'
          const lbl = document.createElement('span')
          lbl.textContent = 'Imports from:'
          mobImports.append(lbl)
          for (const edge of incomingCross) {
            const btn = document.createElement('button')
            btn.type = 'button'
            btn.textContent = `${edge.from} (${edge.pairs.length})`
            btn.addEventListener('click', ev => {
              ev.stopPropagation()
              renderBridgeInspector(edge)
            })
            mobImports.append(btn)
          }
          card.append(top, summary, chips, mobImports, foot)
        } else {
          card.append(top, summary, chips, foot)
        }
        grid.append(card)
        cardByPillar.set(p.id, card)
      }

      row.append(tag, grid)
      layersWrap.append(row)
    }

    canvas.append(layersWrap)
    // Place the overview inside a clean fit-to-viewport container so short laptop screens never need scrolling
    const overviewViewport = document.createElement('div')
    overviewViewport.className = 'arch-overview-viewport'
    overviewViewport.append(canvas)
    stage.append(overviewViewport)
    modulesView.append(bar, stage)

    // Draw SVG cross-pillar arrows with obstacle-free flank routing around intermediate layers
    function drawOverviewEdges() {
      if (modulesView.hidden || archState.pillar !== null) return
      canvas.style.transform = 'none'
      canvas.style.width = ''
      overviewViewport.style.width = ''
      overviewViewport.style.height = ''
      svg.setAttribute('width', '0')
      svg.setAttribute('height', '0')
      edgeLayer.replaceChildren()
      badgeLayer.replaceChildren()
      const cRect = canvas.getBoundingClientRect()
      if (!cRect.width || !cRect.height) return
      const natW = canvas.offsetWidth
      const natH = layersWrap.offsetHeight
      svg.setAttribute('width', String(natW))
      svg.setAttribute('height', String(natH))
      svg.setAttribute('viewBox', `0 0 ${natW} ${natH}`)

      const boxes = new Map()
      for (const [pid, el] of cardByPillar) {
        const r = el.getBoundingClientRect()
        boxes.set(pid, {
          left: r.left - cRect.left,
          right: r.right - cRect.left,
          top: r.top - cRect.top,
          bottom: r.bottom - cRect.top,
          cx: r.left - cRect.left + r.width / 2,
          width: r.width,
        })
      }

      // Compute horizontal extents of each layer so multi-layer edges route cleanly outside them
      const layerBounds = new Map()
      for (const p of arch.pillars) {
        const b = boxes.get(p.id)
        if (!b) continue
        const cur = layerBounds.get(p.layer) ?? { left: Infinity, right: -Infinity, top: Infinity, bottom: -Infinity }
        cur.left = Math.min(cur.left, b.left)
        cur.right = Math.max(cur.right, b.right)
        cur.top = Math.min(cur.top, b.top)
        cur.bottom = Math.max(cur.bottom, b.bottom)
        layerBounds.set(p.layer, cur)
      }

      // Partition into adjacent-layer vs spanning edges so ports & flanks align cleanly
      const sortedEdges = [...arch.crossEdges].sort((a, b) => {
        const ta = boxes.get(a.to), tb = boxes.get(b.to)
        const sa = boxes.get(a.from), sb = boxes.get(b.from)
        return (ta?.cx ?? 0) - (tb?.cx ?? 0) || (sa?.cx ?? 0) - (sb?.cx ?? 0)
      })

      const bottomOutCounts = new Map()
      const inCounts = new Map()
      for (const e of sortedEdges) {
        const span = (archPillarById.get(e.to)?.layer ?? 0) - (archPillarById.get(e.from)?.layer ?? 0)
        if (span <= 1) bottomOutCounts.set(e.from, (bottomOutCounts.get(e.from) ?? 0) + 1)
        inCounts.set(e.to, (inCounts.get(e.to) ?? 0) + 1)
      }
      const bottomOutIdx = new Map()
      const inIdx = new Map()
      let leftFlankCount = 0
      let rightFlankCount = 0

      for (const e of sortedEdges) {
        const sb = boxes.get(e.from)
        const db = boxes.get(e.to)
        if (!sb || !db) continue
        const fromLayer = archPillarById.get(e.from)?.layer ?? 0
        const toLayer = archPillarById.get(e.to)?.layer ?? 0
        const spanLayers = toLayer - fromLayer
        const ii = inIdx.get(e.to) ?? 0
        inIdx.set(e.to, ii + 1)
        const ic = inCounts.get(e.to)
        const tx = db.cx + (ii - (ic - 1) / 2) * Math.min(54, (db.width * 0.45) / Math.max(1, ic))
        const ty = db.top - 3
        const landY = ty - 12

        const edgeKey = `${e.from}->${e.to}`
        const isActive = archState.selectedEdge === edgeKey
        let d, lx, ly

        if (spanLayers > 1) {
          // Measure ALL cards in intermediate layers so the curve passes completely clear outside them
          let midLeft = sb.left
          let midRight = sb.right
          let midTop = Infinity
          let midBottom = -Infinity
          for (let l = fromLayer + 1; l < toLayer; l++) {
            const lb = layerBounds.get(l)
            if (!lb) continue
            midLeft = Math.min(midLeft, lb.left)
            midRight = Math.max(midRight, lb.right)
            midTop = Math.min(midTop, lb.top)
            midBottom = Math.max(midBottom, lb.bottom)
          }
          if (!Number.isFinite(midTop)) midTop = sb.bottom
          if (!Number.isFinite(midBottom)) midBottom = db.top
          const side = tx < sb.cx ? -1 : 1
          const lane = side < 0 ? leftFlankCount++ : rightFlankCount++
          const gutter = 56 + lane * 34
          const flankX = side < 0
            ? Math.max(20, midLeft - gutter)
            : Math.min(canvas.scrollWidth - 20, midRight + gutter)
          // Exit from the side of the source card, run vertically clear past intermediate layers, then turn into target
          const sx = side < 0 ? sb.left : sb.right
          const sy = sb.top + (sb.bottom - sb.top) * 0.56
          const midY = (midTop + midBottom) / 2
          const clearY = Math.min(landY - 12, midBottom + 14)
          const turnY = (clearY + landY) / 2
          d = `M${sx.toFixed(1)} ${sy.toFixed(1)} ` +
              `C${flankX.toFixed(1)} ${sy.toFixed(1)} ${flankX.toFixed(1)} ${(sy + 34).toFixed(1)} ${flankX.toFixed(1)} ${midY.toFixed(1)} ` +
              `V${clearY.toFixed(1)} ` +
              `C${flankX.toFixed(1)} ${turnY.toFixed(1)} ${tx.toFixed(1)} ${turnY.toFixed(1)} ${tx.toFixed(1)} ${landY.toFixed(1)} ` +
              `V${ty.toFixed(1)}`
          lx = flankX
          ly = midY
        } else {
          const oi = bottomOutIdx.get(e.from) ?? 0
          bottomOutIdx.set(e.from, oi + 1)
          const oc = bottomOutCounts.get(e.from)
          const sx = sb.cx + (oi - (oc - 1) / 2) * Math.min(78, (sb.width * 0.5) / Math.max(1, oc))
          const sy = sb.bottom
          const dy = Math.max(16, landY - sy)
          const ctrl = Math.max(20, dy * 0.5)
          d = `M${sx.toFixed(1)} ${sy.toFixed(1)} C${sx.toFixed(1)} ${(sy + ctrl).toFixed(1)} ${tx.toFixed(1)} ${(landY - ctrl).toFixed(1)} ${tx.toFixed(1)} ${landY.toFixed(1)} V${ty.toFixed(1)}`
          lx = 0.5 * (sx + tx)
          ly = 0.5 * (sy + landY)
        }

        const path = document.createElementNS(svgNS, 'path')
        path.setAttribute('d', d)
        path.setAttribute('class', 'arch-edge' + (isActive ? ' edge-active' : ''))
        path.setAttribute('stroke-width', String(Math.min(3.2, 1.6 + e.pairs.length * 0.2)))
        path.setAttribute('marker-end', `url(#${isActive ? 'arch-tip-active' : 'arch-tip'})`)
        path.dataset.edge = edgeKey
        edgeLayer.append(path)

        const srcEl = cardByPillar.get(e.from)
        const dstEl = cardByPillar.get(e.to)
        const badge = document.createElement('button')
        badge.type = 'button'
        badge.className = 'arch-edge-badge' + (isActive ? ' edge-active' : '')
        badge.style.left = `${lx.toFixed(1)}px`
        badge.style.top = `${ly.toFixed(1)}px`
        badge.textContent = `${e.pairs.length}`
        badge.title = `${e.from} → ${e.to}: ${countLabel(e.pairs.length, 'import')} (click to inspect)`
        badge.addEventListener('click', ev => {
          ev.stopPropagation()
          clearArchHighlights()
          archState.selectedEdge = edgeKey
          path.classList.add('edge-active')
          path.setAttribute('marker-end', 'url(#arch-tip-active)')
          badge.classList.add('edge-active')
          srcEl.classList.add('pillar-highlight')
          dstEl.classList.add('pillar-highlight')
          renderBridgeInspector(e)
        })
        badge.addEventListener('mouseenter', () => {
          path.classList.add('edge-hover')
          path.setAttribute('marker-end', 'url(#arch-tip-active)')
          srcEl.classList.add('pillar-hover')
          dstEl.classList.add('pillar-hover')
        })
        badge.addEventListener('mouseleave', () => {
          path.classList.remove('edge-hover')
          if (!path.classList.contains('edge-active')) {
            path.setAttribute('marker-end', 'url(#arch-tip)')
          }
          srcEl.classList.remove('pillar-hover')
          dstEl.classList.remove('pillar-hover')
        })
        badgeLayer.append(badge)
      }

      // On compact desktop/laptop heights, gently scale overview to fit without vertical scrolling
      if (!small.matches) {
        const barH = bar.getBoundingClientRect().height || 44
        const availH = Math.max(320, mapEl.clientHeight - barH - 36)
        const availW = Math.max(360, mapEl.clientWidth - 32)
        const fit = Math.min(1, availH / natH, availW / natW)
        if (fit < 0.995) {
          const s = Math.max(0.65, fit)
          canvas.style.width = `${natW}px`
          canvas.style.transform = `scale(${s.toFixed(4)})`
          overviewViewport.style.width = `${Math.floor(natW * s)}px`
          overviewViewport.style.height = `${Math.floor(natH * s)}px`
        }
      }
    }

    archState.drawFn = drawOverviewEdges
    requestAnimationFrame(drawOverviewEdges)
  }

  function renderPillarDag(pillarId, selectedModId = null) {
    const p = archPillarById.get(pillarId)
    if (!p) {
      renderArchOverview()
      return
    }
    modulesView.replaceChildren()

    const modSet = new Set(p.modules)
    const extIds = new Set()
    for (const id of p.modules) {
      for (const dep of graphData.nodes[id]?.[5] ?? []) {
        if (!modSet.has(dep) && arch.meta[dep]?.role === 'theory') extIds.add(dep)
      }
    }
    const extList = [...extIds].sort((a, b) => (arch.meta[a]?.shortName ?? a).localeCompare(arch.meta[b]?.shortName ?? b, 'en'))

    const internalParents = id => (graphData.nodes[id]?.[5] ?? []).filter(dep => modSet.has(dep))
    const internalChildren = id => (graphData.nodes[id]?.[6] ?? []).filter(u => modSet.has(u))
    const extParents = id => (graphData.nodes[id]?.[5] ?? []).filter(dep => extIds.has(dep))

    // Separate standalone modules (no internal edges and no external prereqs) so they never block edges
    const connectedMods = []
    const standaloneMods = []
    for (const id of p.modules) {
      if (internalParents(id).length || internalChildren(id).length || extParents(id).length) {
        connectedMods.push(id)
      } else {
        standaloneMods.push(id)
      }
    }
    standaloneMods.sort((a, b) => (arch.meta[a].shortLabel || '').localeCompare(arch.meta[b].shortLabel || '', 'en'))

    // Topological ranks for connected modules
    const levels = new Map()
    const ancestors = new Map()
    function depth(id) {
      if (!levels.has(id)) {
        const ps = internalParents(id)
        levels.set(id, 1 + Math.max(-1, ...ps.map(depth)))
        ancestors.set(id, new Set(ps.flatMap(q => [q, ...ancestors.get(q)])))
      }
      return levels.get(id)
    }
    const ranks = []
    for (const id of connectedMods) (ranks[depth(id)] ??= []).push(id)

    // Initial subgroup + alpha sort, followed by 2-pass Sugiyama barycenter ordering to minimize crossings
    for (const row of ranks) {
      row.sort((a, b) => (arch.meta[a].subgroup || '').localeCompare(arch.meta[b].subgroup || '', 'en')
        || (arch.meta[a].shortLabel || '').localeCompare(arch.meta[b].shortLabel || '', 'en'))
    }
    const posOf = new Map()
    const refreshPos = () => {
      posOf.clear()
      ranks.forEach(row => row.forEach((id, i) => posOf.set(id, i)))
    }
    refreshPos()
    for (let pass = 0; pass < 3; pass++) {
      // Top-down: align each node under its parents' average position
      for (let r = 1; r < ranks.length; r++) {
        ranks[r].sort((a, b) => {
          const pa = internalParents(a).map(x => posOf.get(x)).filter(x => x !== undefined)
          const pb = internalParents(b).map(x => posOf.get(x)).filter(x => x !== undefined)
          const ba = pa.length ? pa.reduce((s, x) => s + x, 0) / pa.length : posOf.get(a)
          const bb = pb.length ? pb.reduce((s, x) => s + x, 0) / pb.length : posOf.get(b)
          return ba - bb || (arch.meta[a].subgroup || '').localeCompare(arch.meta[b].subgroup || '', 'en')
        })
        refreshPos()
      }
      // Bottom-up: align parents above their children's average position
      for (let r = ranks.length - 2; r >= 0; r--) {
        ranks[r].sort((a, b) => {
          const ca = internalChildren(a).map(x => posOf.get(x)).filter(x => x !== undefined)
          const cb = internalChildren(b).map(x => posOf.get(x)).filter(x => x !== undefined)
          const ba = ca.length ? ca.reduce((s, x) => s + x, 0) / ca.length : posOf.get(a)
          const bb = cb.length ? cb.reduce((s, x) => s + x, 0) / cb.length : posOf.get(b)
          return ba - bb
        })
        refreshPos()
      }
    }
    // Also order external prerequisites to sit directly above the internal modules that import them
    extList.sort((a, b) => {
      const ca = (graphData.nodes[a]?.[6] ?? []).filter(u => posOf.has(u)).map(u => posOf.get(u))
      const cb = (graphData.nodes[b]?.[6] ?? []).filter(u => posOf.has(u)).map(u => posOf.get(u))
      const ba = ca.length ? ca.reduce((s, x) => s + x, 0) / ca.length : 0
      const bb = cb.length ? cb.reduce((s, x) => s + x, 0) / cb.length : 0
      return ba - bb || (arch.meta[a]?.shortLabel || '').localeCompare(arch.meta[b]?.shortLabel || '', 'en')
    })

    // Transitive reduction within the pillar so arrows stay crisp; direct external edges stay intact.
    const reducedEdges = []
    for (const id of connectedMods) {
      const ps = internalParents(id)
      const direct = ps.filter(q => !ps.some(r => ancestors.get(r).has(q)))
      for (const q of direct) reducedEdges.push({ from: q, to: id, external: false })
      for (const dep of extParents(id)) {
        reducedEdges.push({ from: dep, to: id, external: true })
      }
    }

    // Sub-toolbar with back button & pillar switcher
    const bar = document.createElement('div')
    bar.className = 'arch-bar'
    const left = document.createElement('div')
    left.className = 'arch-bar-left'
    const back = document.createElement('a')
    back.className = 'arch-back'
    back.href = '#modules'
    back.append(makeIcon('back', 15), document.createTextNode(' All pillars'))
    const sep = document.createElement('span')
    sep.className = 'arch-sep'
    sep.textContent = '/'
    const crumb = document.createElement('span')
    crumb.className = 'arch-crumb'
    crumb.style.setProperty('--pillar-accent', p.color)
    crumb.textContent = p.title
    const stats = document.createElement('span')
    stats.className = 'arch-stats'
    stats.textContent = `${p.modules.length} modules · ${countLabel(p.defs, 'def')} · ${countLabel(p.theorems, 'thm')}`
    left.append(back, sep, crumb, stats)

    const right = document.createElement('div')
    right.className = 'arch-bar-right'
    const switcher = document.createElement('div')
    switcher.className = 'pillar-pills'
    const overviewPill = document.createElement('a')
    overviewPill.href = '#modules'
    overviewPill.className = 'pillar-pill'
    overviewPill.textContent = 'Overview'
    switcher.append(overviewPill)
    for (const other of arch.pillars) {
      const a = document.createElement('a')
      a.href = '#modules/' + encodeURIComponent(other.id)
      a.className = 'pillar-pill' + (other.id === pillarId ? ' active' : '')
      a.style.setProperty('--pillar-accent', other.color)
      a.textContent = other.id
      switcher.append(a)
    }
    if (graphData.pillars['pillar-' + pillarId]) {
      const proofJump = makeLink('#pillar-' + encodeURIComponent(pillarId), 'Proofs', 'arrow', 'arch-proof-jump', false)
      right.append(switcher, proofJump)
    } else {
      right.append(switcher)
    }
    bar.append(left, right)

    // Pillar DAG stage with scalable viewport wrapper
    const stage = document.createElement('div')
    stage.className = 'arch-stage pillar-dag-stage'
    const viewport = document.createElement('div')
    viewport.className = 'pillar-dag-viewport'
    const canvas = document.createElement('div')
    canvas.className = 'pillar-dag-canvas'
    canvas.style.setProperty('--pillar-accent', p.color)

    const svg = document.createElementNS(svgNS, 'svg')
    svg.className.baseVal = 'pillar-dag-svg'
    svg.setAttribute('aria-hidden', 'true')
    const defs = document.createElementNS(svgNS, 'defs')
    makeSvgMarker(defs, 'dag-tip', '#8e7c96')
    makeSvgMarker(defs, 'dag-tip-ext', '#96879f')
    makeSvgMarker(defs, 'dag-tip-prereq', '#4d227a')
    makeSvgMarker(defs, 'dag-tip-dep', '#b01e6e')
    svg.append(defs)
    const edgeLayer = document.createElementNS(svgNS, 'g')
    svg.append(edgeLayer)
    canvas.append(svg)

    const elById = new Map()
    const makeModCard = id => {
      const m = arch.meta[id]
      const a = document.createElement('a')
      a.className = 'mod-card'
      a.href = '#' + id
      a.dataset.modId = id
      a.title = m.name
      if (m.subgroup) {
        const sub = document.createElement('small')
        sub.className = 'mod-subgroup'
        sub.textContent = m.subgroup
        a.append(sub)
      }
      const title = document.createElement('strong')
      title.textContent = m.shortLabel || m.label
      const counts = document.createElement('span')
      counts.className = 'mod-counts'
      counts.textContent = `${countLabel(m.defs, 'def')} · ${countLabel(m.theorems, 'thm')}`
      a.append(title, counts)
      elById.set(id, a)
      return a
    }

    if (extList.length) {
      const extBand = document.createElement('div')
      extBand.className = 'ext-strip'
      const extLbl = document.createElement('div')
      extLbl.className = 'ext-strip-label'
      extLbl.textContent = `External prerequisites from other pillars (${extList.length})`
      const extRow = document.createElement('div')
      extRow.className = 'ext-strip-chips'
      for (const id of extList) {
        const m = arch.meta[id]
        const a = document.createElement('a')
        a.className = 'ext-chip'
        a.href = '#' + id
        a.style.setProperty('--pillar-accent', arch.accents[m.pillar] ?? '#4d227a')
        a.title = m.name
        const sm = document.createElement('small')
        sm.textContent = m.subgroup ? `${m.pillar} · ${m.subgroup}` : m.pillar
        const title = document.createElement('span')
        title.textContent = m.shortLabel || m.label
        a.append(sm, title)
        extRow.append(a)
        elById.set(id, a)
      }
      extBand.append(extLbl, extRow)
      canvas.append(extBand)
    }

    if (ranks.length) {
      const ranksWrap = document.createElement('div')
      ranksWrap.className = 'dag-ranks'
      for (const row of ranks) {
        const rankEl = document.createElement('div')
        rankEl.className = 'dag-rank'
        for (const id of row) rankEl.append(makeModCard(id))
        ranksWrap.append(rankEl)
      }
      canvas.append(ranksWrap)
    }

    if (standaloneMods.length) {
      const soloBand = document.createElement('div')
      soloBand.className = 'solo-strip'
      const soloLbl = document.createElement('div')
      soloLbl.className = 'solo-strip-label'
      soloLbl.textContent = `Standalone modules in ${p.title} (${standaloneMods.length} · no internal imports)`
      const soloRow = document.createElement('div')
      soloRow.className = 'solo-strip-cards'
      for (const id of standaloneMods) soloRow.append(makeModCard(id))
      soloBand.append(soloLbl, soloRow)
      canvas.append(soloBand)
    }

    viewport.append(canvas)

    const legend = document.createElement('div')
    legend.className = 'dag-legend'
    legend.innerHTML = '<span><i class="swatch prereq"></i>Imports</span><span><i class="swatch dep"></i>Imported by</span><span><i class="swatch ext"></i>External pillar import</span><span class="dag-hint">Hover to trace · Click to inspect</span>'
    stage.append(viewport, legend)
    modulesView.append(bar, stage)

    dagZoom.canvas = canvas
    dagZoom.viewport = viewport

    const visSet = new Set(elById.keys())
    function collectReach(startId, dirIdx) {
      const out = new Set()
      const q = [startId]
      while (q.length) {
        const cur = q.shift()
        for (const nxt of graphData.nodes[cur]?.[dirIdx] ?? []) {
          if (visSet.has(nxt) && !out.has(nxt)) {
            out.add(nxt)
            q.push(nxt)
          }
        }
      }
      return out
    }

    let edgePaths = []
    let pinnedMod = selectedModId && visSet.has(selectedModId) ? selectedModId : null

    function applyHighlight(focusId) {
      const activeId = focusId ?? pinnedMod
      canvas.classList.toggle('dag-focus', Boolean(activeId))
      const prereqs = activeId ? collectReach(activeId, 5) : new Set()
      const dependents = activeId ? collectReach(activeId, 6) : new Set()
      for (const [id, el] of elById) {
        el.classList.toggle('mod-selected', id === pinnedMod)
        el.classList.toggle('mod-self', id === activeId)
        el.classList.toggle('mod-prereq', prereqs.has(id))
        el.classList.toggle('mod-dep', dependents.has(id))
      }
      for (const { from, to, external, path } of edgePaths) {
        const isPrereq = activeId && (to === activeId || prereqs.has(to)) && (from === activeId || prereqs.has(from))
        const isDep = activeId && (from === activeId || dependents.has(from)) && (to === activeId || dependents.has(to))
        path.classList.toggle('edge-prereq', Boolean(isPrereq))
        path.classList.toggle('edge-dep', Boolean(isDep))
        if (isPrereq) path.setAttribute('marker-end', 'url(#dag-tip-prereq)')
        else if (isDep) path.setAttribute('marker-end', 'url(#dag-tip-dep)')
        else path.setAttribute('marker-end', `url(#${external ? 'dag-tip-ext' : 'dag-tip'})`)
      }
    }

    for (const [id, el] of elById) {
      el.addEventListener('mouseenter', () => applyHighlight(id))
      el.addEventListener('mouseleave', () => applyHighlight(null))
    }

    archState.applySelection = id => {
      pinnedMod = id && visSet.has(id) ? id : null
      applyHighlight(null)
    }

    // Measure unscaled coordinates inside canvas (temporarily resetting transform for exact geometry)
    function drawPillarEdges(refit = true) {
      if (modulesView.hidden || archState.pillar !== pillarId) return
      const prevTransform = canvas.style.transform
      canvas.style.transform = 'none'
      edgeLayer.replaceChildren()
      edgePaths = []

      const cRect = canvas.getBoundingClientRect()
      if (!cRect.width || !cRect.height) return
      const cw = canvas.scrollWidth
      const ch = canvas.scrollHeight
      svg.setAttribute('width', String(cw))
      svg.setAttribute('height', String(ch))
      svg.setAttribute('viewBox', `0 0 ${cw} ${ch}`)

      const boxes = new Map()
      const allCardBoxes = []
      for (const [id, el] of elById) {
        const r = el.getBoundingClientRect()
        const b = {
          id,
          left: r.left - cRect.left,
          right: r.right - cRect.left,
          top: r.top - cRect.top,
          bottom: r.bottom - cRect.top,
          cx: r.left - cRect.left + r.width / 2,
          width: r.width,
        }
        boxes.set(id, b)
        allCardBoxes.push(b)
      }

      // Find nearest clear horizontal corridor x-coordinate whenever a direct cubic clips any intervening card
      function findClearX(sx, tx, sy, ty, fromId, toId, laneShift) {
        const blockers = allCardBoxes.filter(b =>
          b.id !== fromId && b.id !== toId && b.bottom > sy + 6 && b.top < ty - 6
        )
        if (!blockers.length) return null
        const ctrl = Math.max(22, (ty - sy) * 0.48)
        let directBlocked = false
        for (let step = 1; step <= 9; step++) {
          const t = step / 10
          const u = 1 - t
          const x = u * u * u * sx + 3 * u * u * t * sx + 3 * u * t * t * tx + t * t * t * tx
          const y = u * u * u * sy + 3 * u * u * t * (sy + ctrl) + 3 * u * t * t * (ty - ctrl) + t * t * t * ty
          if (blockers.some(b => x > b.left - 8 && x < b.right + 8 && y > b.top - 4 && y < b.bottom + 4)) {
            directBlocked = true
            break
          }
        }
        if (!directBlocked) return null

        const prefX = (sx + tx) / 2
        const hitsAt = x => blockers.some(b => x > b.left - 8 && x < b.right + 8)
        const sorted = [...blockers].sort((a, b) => a.left - b.left)
        const candidates = [Math.max(12, sorted[0].left - 18 - laneShift)]
        for (let i = 0; i < sorted.length - 1; i++) {
          const gap = sorted[i + 1].left - sorted[i].right
          if (gap >= 10) candidates.push((sorted[i].right + sorted[i + 1].left) / 2)
        }
        candidates.push(Math.min(cw - 12, sorted.at(-1).right + 18 + laneShift))
        const clear = candidates.filter(x => !hitsAt(x))
        const pool = clear.length ? clear : candidates
        pool.sort((a, b) => Math.abs(a - prefX) - Math.abs(b - prefX))
        return pool[0]
      }

      const incoming = new Map()
      for (const e of reducedEdges) {
        if (!boxes.has(e.from) || !boxes.has(e.to)) continue
        if (!incoming.has(e.to)) incoming.set(e.to, [])
        incoming.get(e.to).push(e)
      }

      let routedLane = 0
      for (const [to, list] of incoming) {
        list.sort((a, b) => boxes.get(a.from).cx - boxes.get(b.from).cx)
        const tb = boxes.get(to)
        list.forEach((e, i) => {
          const fb = boxes.get(e.from)
          const spread = Math.min(20, (tb.width * 0.5) / Math.max(1, list.length))
          const tx = tb.cx + (i - (list.length - 1) / 2) * spread
          const ty = tb.top - 3
          const landY = ty - 12
          const sx = fb.cx
          const sy = fb.bottom

          const detourX = findClearX(sx, tx, sy, landY, e.from, e.to, (routedLane++ % 4) * 8)
          let d
          if (detourX !== null) {
            const y1 = sy + 18
            const y2 = landY - 18
            const midY = (y1 + y2) / 2
            d = `M${sx.toFixed(1)} ${sy.toFixed(1)} ` +
                `C${sx.toFixed(1)} ${(sy + 16).toFixed(1)} ${detourX.toFixed(1)} ${y1.toFixed(1)} ${detourX.toFixed(1)} ${midY.toFixed(1)} ` +
                `C${detourX.toFixed(1)} ${y2.toFixed(1)} ${tx.toFixed(1)} ${(landY - 16).toFixed(1)} ${tx.toFixed(1)} ${landY.toFixed(1)} ` +
                `V${ty.toFixed(1)}`
          } else {
            const ctrl = Math.max(18, (landY - sy) * 0.5)
            d = `M${sx.toFixed(1)} ${sy.toFixed(1)} C${sx.toFixed(1)} ${(sy + ctrl).toFixed(1)} ${tx.toFixed(1)} ${(landY - ctrl).toFixed(1)} ${tx.toFixed(1)} ${landY.toFixed(1)} V${ty.toFixed(1)}`
          }

          const path = document.createElementNS(svgNS, 'path')
          path.setAttribute('d', d)
          path.setAttribute('class', 'dag-edge' + (e.external ? ' external' : ''))
          path.setAttribute('marker-end', `url(#${e.external ? 'dag-tip-ext' : 'dag-tip'})`)
          edgeLayer.append(path)
          edgePaths.push({ ...e, path })
        })
      }

      if (refit) fitDagZoom()
      else canvas.style.transform = prevTransform
      applyHighlight(null)
    }

    archState.drawFn = () => drawPillarEdges(true)
    requestAnimationFrame(() => drawPillarEdges(true))
  }

  // =====================================================================
  // Inspector (enhanced for modules, preserved for declarations)
  // =====================================================================
  function renderInspector(key) {
    const entry = graphData.nodes[key]
    if (!entry) {
      hideInspector()
      return
    }
    const [kind, title, summary, docHref, srcHref, deps, usedBy] = entry
    const isModule = kind === 'Module'
    const modMeta = isModule ? arch?.meta?.[key] : null
    const section = document.createElement('section')

    const header = document.createElement('div')
    header.className = 'inspector-head'
    const ey = document.createElement('div')
    ey.className = 'eyebrow'
    if (modMeta) {
      const roleLabel = modMeta.role === 'umbrella' ? 'Umbrella barrel'
        : modMeta.role === 'example' ? 'Worked example'
        : `${archPillarById.get(modMeta.pillar)?.title ?? modMeta.pillar}${modMeta.subgroup ? ' · ' + modMeta.subgroup : ''} · Module`
      ey.textContent = roleLabel
      ey.style.color = arch.accents[modMeta.pillar] ?? ''
    } else {
      ey.textContent = kind
    }
    const closeBtn = document.createElement('button')
    closeBtn.type = 'button'
    closeBtn.className = 'inspector-close'
    closeBtn.setAttribute('aria-label', 'Close details')
    closeBtn.append(makeIcon('close', 18))
    closeBtn.addEventListener('click', dismissInspector)
    header.append(ey, closeBtn)

    const h2 = document.createElement('h2')
    h2.textContent = modMeta?.shortLabel || title
    section.append(header, h2)

    if (modMeta) {
      const codeName = document.createElement('div')
      codeName.className = 'inspector-qualname'
      codeName.textContent = modMeta.name
      section.append(codeName)

      const pills = document.createElement('div')
      pills.className = 'inspector-pills'
      if (modMeta.role === 'umbrella') {
        const s = document.createElement('span')
        s.textContent = `Re-exports ${countLabel(deps.length, 'module')}`
        pills.append(s)
      } else {
        const s1 = document.createElement('span')
        s1.textContent = countLabel(modMeta.defs, 'definition')
        const s2 = document.createElement('span')
        s2.textContent = countLabel(modMeta.theorems, 'theorem')
        pills.append(s1, s2)
      }
      section.append(pills)
    }

    const p = document.createElement('p')
    p.textContent = summary
    const actions = document.createElement('div')
    actions.className = 'inspector-actions'
    actions.append(
      makeLink(docHref, isModule ? 'Open module in docs' : 'Read in API docs', 'north', 'link', true),
      makeLink(srcHref, 'GitHub source', 'north', 'link', true),
    )
    if (modMeta && modMeta.role === 'theory' && graphData.pillars['pillar-' + modMeta.pillar]) {
      actions.append(makeLink('#pillar-' + encodeURIComponent(modMeta.pillar), `View ${modMeta.pillar} proofs`, 'arrow', 'link', false))
    }
    if (!isModule && activeView !== localView && !small.matches) {
      const isolate = document.createElement('button')
      isolate.type = 'button'
      isolate.className = 'link isolate-btn'
      isolate.textContent = 'Isolate proof chain'
      isolate.addEventListener('click', () => showProofCone(key))
      actions.append(isolate)
    }

    section.append(p, actions)

    if (modMeta) {
      const appendList = (heading, ids) => {
        if (!ids.length) return
        const h4 = document.createElement('h4')
        h4.textContent = heading
        section.append(h4)
        const list = document.createElement('div')
        list.className = 'inspector-list'
        for (const depId of ids) {
          const dep = graphData.nodes[depId]
          if (!dep) continue
          const dm = arch.meta[depId]
          const baseName = dm?.shortLabel || dep[1]
          let label = baseName
          if (dm && dm.role === 'theory') {
            if (dm.pillar !== modMeta.pillar) {
              const scope = dm.subgroup ? `${dm.pillar} · ${dm.subgroup}` : dm.pillar
              label = `${baseName} (${scope})`
            } else if (dm.subgroup && dm.subgroup !== modMeta.subgroup) {
              label = `${dm.subgroup} · ${baseName}`
            }
          }
          list.append(makeLink('#' + depId, label, 'arrow', ''))
        }
        section.append(list)
      }
      appendList(modMeta.role === 'umbrella' ? 'Re-exports' : 'Imports', deps)
      const theoryUsers = usedBy.filter(id => arch.meta[id]?.role === 'theory')
      const exampleUsers = usedBy.filter(id => arch.meta[id]?.role === 'example')
      appendList('Imported by (theory)', theoryUsers)
      appendList('Used in worked examples', exampleUsers)
    } else {
      for (const [heading, ids] of [['Depends on', deps], ['Used by', usedBy]]) {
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
    }

    inspector.replaceChildren(section)
    inspector.hidden = false
    if (small.matches && isModule) inspector.scrollIntoView({ behavior: 'smooth', block: 'nearest' })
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
    mapEl.classList.remove('arch-mode')
    area.classList.remove('has-arch-bar')
    const node = nodesByView.get(localView)?.get(key) ?? null
    highlightTrace(localView, node)
    draw(localView)
    renderInspector(key)
    fitView(localView, true)
  }

  function selectNode() {
    let id = decodeHash(location.hash.slice(1))
    if (!id) id = small.matches ? defaultNode : 'modules'

    const isModulesSub = id.startsWith('modules/') && archPillarById.has(id.slice(8))
    if (small.matches && (id === 'proofs' || graphData.pillars[id])) id = defaultNode
    const key = (id === 'proofs' || id === 'modules' || isModulesSub || graphData.pillars[id] || graphData.nodes[id]) ? id : 'modules'

    const isNode = Boolean(graphData.nodes[key])
    const isModuleNode = isNode && graphData.nodes[key][0] === 'Module'
    const inArch = key === 'modules' || isModulesSub || isModuleNode

    let view = null
    let node = null

    if (inArch) {
      view = modulesView
    } else if (small.matches) {
      view = localView
    } else if (key === 'proofs' || graphData.pillars[key]) {
      view = views.find(v => v.dataset.view === key)
    } else if (isNode) {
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

    if (!view) view = modulesView

    for (const v of views) v.hidden = view !== v
    activeView = view

    const inModules = view === modulesView
    mapEl.classList.toggle('arch-mode', inModules)
    area.classList.toggle('has-arch-bar', inModules)
    for (const a of links) a.classList.toggle('active', a.hash === (inModules ? '#modules' : '#proofs'))
    if (pillar) {
      pillar.value = view.dataset.view.startsWith('pillar-') ? view.dataset.view : 'proofs'
      pillar.hidden = inModules
    }
    if (focus) {
      focus.value = (!isNode || isModuleNode) ? 'modules' : key
    }

    if (inModules) {
      archState.selectedEdge = null
      if (key === 'modules') {
        archState.pillar = null
        archState.selectedMod = null
        renderArchOverview()
        mapEl.scrollTop = 0
        hideInspector()
      } else if (isModulesSub) {
        archState.pillar = key.slice(8)
        archState.selectedMod = null
        renderPillarDag(archState.pillar, null)
        mapEl.scrollTop = 0
        hideInspector()
      } else if (isModuleNode) {
        const m = arch?.meta?.[key]
        archState.selectedMod = key
        if (m && m.role === 'theory' && archPillarById.has(m.pillar)) {
          const samePillar = archState.pillar === m.pillar && modulesView.querySelector('.pillar-dag-canvas')
          archState.pillar = m.pillar
          if (samePillar && archState.applySelection) {
            archState.applySelection(key)
          } else {
            renderPillarDag(m.pillar, key)
            mapEl.scrollTop = 0
          }
        } else {
          if (archState.pillar !== null || !modulesView.querySelector('.arch-canvas')) {
            archState.pillar = null
            renderArchOverview()
          }
        }
        renderInspector(key)
      }
      if (zoomTools) {
        zoomTools.hidden = small.matches || !archState.pillar
      }
    } else {
      if (zoomTools) zoomTools.hidden = small.matches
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
  }

  if (pillar) pillar.addEventListener('change', () => { location.hash = encodeURIComponent(pillar.value) })
  if (focus) focus.addEventListener('change', () => { location.hash = encodeURIComponent(focus.value) })
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && !inspector.hidden) {
      dismissInspector()
    }
  })
  window.addEventListener('hashchange', selectNode)
  small.addEventListener('change', selectNode)
  let resizeRaf = 0
  let lastMapW = 0
  let lastMapH = 0
  new ResizeObserver(() => {
    cancelAnimationFrame(resizeRaf)
    resizeRaf = requestAnimationFrame(() => {
      if (!activeView) return
      const w = mapEl.offsetWidth
      const h = mapEl.offsetHeight
      if (w === lastMapW && h === lastMapH) return
      lastMapW = w
      lastMapH = h
      if (activeView === modulesView) {
        if (archState.drawFn) archState.drawFn()
        return
      }
      if (small.matches) return
      drawnViews.delete(activeView)
      draw(activeView)
      fitView(activeView, exactFitted)
    })
  }).observe(mapEl)

  selectNode()
}
