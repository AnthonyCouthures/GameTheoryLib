{
  // Links can name anything, so #constructor must not find Object.prototype.constructor.
  for (const map of [graphData.nodes, graphData.pillars, graphData.arch.meta, graphData.proofs.meta, graphData.proofs.statements]) Object.setPrototypeOf(map, null)

  const area = document.querySelector('.map-area')
  const mapEl = area.querySelector('.map')
  const inspector = area.querySelector('.inspector')
  const focus = document.querySelector('#focus')
  const zoomInBtn = document.querySelector('#zoom-in')
  const zoomOutBtn = document.querySelector('#zoom-out')
  const zoomFitBtn = document.querySelector('#zoom-fit')
  const zoomTools = document.querySelector('.zoom-tools')

  const modulesView = area.querySelector('[data-view="modules"]')
  const proofsView = area.querySelector('[data-view="proofs"]')
  const links = [...document.querySelectorAll('.graph-bar .switch a')]
  const small = matchMedia('(max-width: 820px)')
  const decodeHash = h => { try { return decodeURIComponent(h) } catch { return h } }
  const svgNS = 'http://www.w3.org/2000/svg'
  const arch = graphData.arch
  const proofsData = graphData.proofs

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

  const glyphPaths = {
    arrow: 'M4 12h16m-7-7 7 7-7 7',
    back: 'M20 12H4m7-7-7 7 7 7',
    north: 'M5 19 19 5M6 5h13v13',
    close: 'M5 5l14 14m0-14L5 19',
    graph: 'M15 5a3 3 0 1 1-6 0 3 3 0 1 1 6 0ZM7.5 18.5a3 3 0 1 1-6 0 3 3 0 1 1 6 0Zm15 0a3 3 0 1 1-6 0 3 3 0 1 1 6 0ZM12 8v3.5M4.5 15.5v-4h15v4',
    search: 'M16.5 16.5 21 21M18.5 10.5a8 8 0 1 1-16 0 8 8 0 0 1 16 0',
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

  function countLabel(n, singular, plural = singular + 's') {
    return `${n} ${n === 1 ? singular : plural}`
  }

  // Safely render inline markdown (`code`, **bold**, *italic*) as DOM nodes
  function appendRichText(parent, text) {
    const re = /(`[^`]+`|\*\*[^*]+\*\*|\*[^*]+\*)/g
    let last = 0
    for (const m of text.matchAll(re)) {
      if (m.index > last) parent.append(document.createTextNode(text.slice(last, m.index)))
      const tok = m[0]
      let el
      if (tok.startsWith('`')) { el = document.createElement('code'); el.textContent = tok.slice(1, -1) }
      else if (tok.startsWith('**')) { el = document.createElement('strong'); el.textContent = tok.slice(2, -2) }
      else { el = document.createElement('em'); el.textContent = tok.slice(1, -1) }
      parent.append(el)
      last = m.index + tok.length
    }
    if (last < text.length) parent.append(document.createTextNode(text.slice(last)))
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
    p.style.fill = color
    m.append(p)
    defs.append(m)
  }

  // =====================================================================
  // Pan and zoom, shared by the module overview and the graphs of modules and proofs
  // =====================================================================
  // On wide screens the canvas moves freely inside its stage. Phones scroll the page instead.
  const dagZoom = {
    stage: null,
    canvas: null,
    viewport: null,
    x: 0,
    y: 0,
    scale: 1,
    baseW: 0,
    baseH: 0,
  }

  function setPanZoom(stage, viewport, canvas) {
    Object.assign(dagZoom, { stage, viewport, canvas })
    stage?.classList.add('pan-stage')
  }

  function showScale() {
    if (zoomFitBtn) zoomFitBtn.textContent = `${Math.round(dagZoom.scale * 100)}%`
  }

  function applyPanZoom() {
    const { stage, canvas, scale, baseW, baseH } = dagZoom
    // Always keep a part of the graph in sight.
    const keep = 90
    dagZoom.x = Math.min(stage.clientWidth - keep, Math.max(keep - baseW * scale, dagZoom.x))
    dagZoom.y = Math.min(stage.clientHeight - keep, Math.max(keep - baseH * scale, dagZoom.y))
    canvas.style.transform = `translate(${dagZoom.x.toFixed(1)}px, ${dagZoom.y.toFixed(1)}px) scale(${scale.toFixed(4)})`
    showScale()
  }

  /** Scales by `factor` and keeps the point of the stage at (px, py) in place, by default its center. */
  function zoomBy(factor, px, py) {
    if (!dagZoom.canvas || small.matches) return
    px ??= dagZoom.stage.clientWidth / 2
    py ??= dagZoom.stage.clientHeight / 2
    const next = Math.min(2.5, Math.max(0.08, dagZoom.scale * factor))
    const ratio = next / dagZoom.scale
    dagZoom.x = px - (px - dagZoom.x) * ratio
    dagZoom.y = py - (py - dagZoom.y) * ratio
    dagZoom.scale = next
    applyPanZoom()
  }

  function fitDagZoom() {
    const { stage, canvas, viewport } = dagZoom
    if (!canvas || !viewport) return
    canvas.style.transform = 'none'
    viewport.style.width = ''
    viewport.style.height = ''
    dagZoom.baseW = canvas.scrollWidth
    dagZoom.baseH = canvas.scrollHeight
    if (small.matches) {
      const availW = Math.max(300, mapEl.clientWidth - 48)
      dagZoom.scale = dagZoom.baseW > availW ? Math.max(0.18, availW / dagZoom.baseW) : 1
      canvas.style.transform = `scale(${dagZoom.scale.toFixed(4)})`
      viewport.style.width = `${Math.ceil(dagZoom.baseW * dagZoom.scale)}px`
      viewport.style.height = `${Math.ceil(dagZoom.baseH * dagZoom.scale)}px`
      showScale()
      return
    }
    // Show the full width. Show the full height too, unless the text would become too small to read.
    const legendH = stage.querySelector('.dag-legend')?.offsetHeight ?? 0
    const availW = stage.clientWidth - 32
    const availH = stage.clientHeight - 28 - (legendH ? legendH + 12 : 0)
    dagZoom.scale = Math.max(0.08, Math.min(1, availW / dagZoom.baseW, Math.max(0.5, availH / dagZoom.baseH)))
    dagZoom.x = (stage.clientWidth - dagZoom.baseW * dagZoom.scale) / 2
    dagZoom.y = 14
    applyPanZoom()
  }

  /** Moves the graph just enough to show the card `el`, beside the inspector if it is open. */
  function revealCard(el) {
    if (small.matches || !el || !dagZoom.canvas?.contains(el)) return
    const box = el.getBoundingClientRect()
    const view = dagZoom.stage.getBoundingClientRect()
    const right = inspector.hidden ? view.right : Math.min(view.right, inspector.getBoundingClientRect().left)
    const shift = (from, to, low, high) => from < low ? low - from : to > high ? Math.max(high - to, low - from) : 0
    dagZoom.x += shift(box.left, box.right, view.left + 24, right - 24)
    dagZoom.y += shift(box.top, box.bottom, view.top + 24, view.bottom - 60)
    applyPanZoom()
  }

  // =====================================================================
  // Global state & lookup maps
  // =====================================================================
  const archPillarById = new Map((arch?.pillars ?? []).map(p => [p.id, p]))
  const chapterById = new Map(proofsData.chapters.map(c => [c.id, c]))
  const sectionById = new Map(proofsData.chapters.flatMap(c => c.sections.map(s => [s.id, { ...s, chapter: c }])))
  // The addresses of chapters and sections are those of the blueprint dependency graph.
  const chapterHash = c => '#chapter=' + c.id
  const sectionHash = s => `#chapter=${s.chapter.id}&section=${s.id}`
  const blueprintGraph = 'blueprint/dep_graph_document.html'
  const numbered = x => x.num ? `${x.num} ${x.title}` : x.title
  const totalTheorems = proofsData.chapters.reduce((n, c) => n + c.total, 0)
  const layerNames = ['Foundations', 'Core theory', 'Game models', 'Higher layers']

  const state = {
    mode: 'modules',        // 'modules' | 'proofs'
    modPillar: null,
    proofAtlas: false,
    proofChapter: null,
    proofSection: null,
    proofModule: 'ALL',
    proofScope: 'headline', // 'headline' | 'all'
    proofLabels: 'human',   // 'human' | 'lean'
    proofConeId: null,
    proofSearch: '',
    selectedId: null,
    selectedEdge: null,
    drawFn: null,
    applySelection: null,
  }

  function hideInspector() {
    inspector.hidden = true
    inspector.replaceChildren()
  }

  function clearHighlights() {
    state.selectedEdge = null
    if (state.applySelection) state.applySelection(null)
    area.querySelectorAll('.edge-active, .edge-hover, .pillar-highlight, .pillar-hover, .mod-selected').forEach(el => {
      el.classList.remove('edge-active', 'edge-hover', 'pillar-highlight', 'pillar-hover', 'mod-selected')
    })
    area.querySelectorAll('.arch-edge').forEach(path => {
      path.setAttribute('marker-end', 'url(#arch-tip)')
    })
  }

  function dismissInspector() {
    hideInspector()
    clearHighlights()
    const current = decodeHash(location.hash.slice(1))
    if (state.mode === 'modules') {
      state.selectedId = null
      if (current.startsWith('module-')) {
        history.replaceState(null, '', state.modPillar ? '#modules/' + encodeURIComponent(state.modPillar) : '#modules')
      }
    } else if (state.mode === 'proofs') {
      state.selectedId = null
      if (!state.proofConeId && state.proofSection && graphData.nodes[current] && graphData.nodes[current][0] !== 'Module') {
        history.replaceState(null, '', sectionHash(sectionById.get(state.proofSection)))
      }
    }
  }

  mapEl.addEventListener('click', e => {
    const interactive = e.target.closest('.mod-card, .ext-chip, .pillar-card, .arch-edge-badge, .arch-bar button, .arch-bar a, .arch-bar select, .arch-bar input, .proofs-sidebar, .atlas-card a, .atlas-card button, .landmark-card')
    if (!interactive && !inspector.hidden && !small.matches) {
      dismissInspector()
    }
  }, true)

  mapEl.addEventListener('click', e => {
    const link = e.target.closest('a.mod-card, a.ext-chip, a.pillar-mod-chip, a.ps-result, a.ps-landmark-link, a.landmark-card, .atlas-thm-list a')
    if (!link?.hash) return
    const target = decodeHash(link.hash.slice(1))
    if (target && target === decodeHash(location.hash.slice(1)) && graphData.nodes[target]) {
      e.preventDefault()
      selectRoute()
    }
  })

  const inStage = e => !small.matches && dagZoom.canvas && dagZoom.stage.contains(e.target)
  const stagePoint = (x, y) => {
    const box = dagZoom.stage.getBoundingClientRect()
    return [x - box.left, y - box.top]
  }

  mapEl.addEventListener('wheel', e => {
    if (!inStage(e)) return
    e.preventDefault()
    // Browsers report the wheel in pixels, lines or pages. A trackpad pinch arrives as Ctrl and small steps.
    const unit = e.deltaMode === 1 ? 33 : e.deltaMode === 2 ? 400 : 1
    const delta = Math.max(-240, Math.min(240, e.deltaY * unit))
    zoomBy(Math.exp(-delta * (e.ctrlKey && Math.abs(delta) < 50 ? 0.01 : 0.0015)), ...stagePoint(e.clientX, e.clientY))
  }, { passive: false })

  // Drag with the mouse or a finger to move the graph, and pinch with two fingers to zoom.
  const pointers = new Map()
  let dragging = false
  mapEl.addEventListener('pointerdown', e => {
    if (!inStage(e) || e.button !== 0) return
    if (!pointers.size) dragging = false
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY, startX: e.clientX, startY: e.clientY })
  })
  window.addEventListener('pointermove', e => {
    const p = pointers.get(e.pointerId)
    if (!p || !dagZoom.canvas) return
    if (e.pointerType === 'mouse' && !(e.buttons & 1)) { endDrag(e); return }
    // A small movement is still a click on a card.
    if (!dragging && pointers.size === 1 && Math.hypot(e.clientX - p.startX, e.clientY - p.startY) < 5) return
    dragging = true
    dagZoom.stage.classList.add('panning')
    const other = [...pointers].find(([id]) => id !== e.pointerId)?.[1]
    if (other) {
      const before = Math.hypot(p.x - other.x, p.y - other.y)
      const after = Math.hypot(e.clientX - other.x, e.clientY - other.y)
      if (before > 0) zoomBy(after / before, ...stagePoint((e.clientX + other.x) / 2, (e.clientY + other.y) / 2))
    }
    dagZoom.x += (e.clientX - p.x) / pointers.size
    dagZoom.y += (e.clientY - p.y) / pointers.size
    p.x = e.clientX
    p.y = e.clientY
    applyPanZoom()
  })
  function endDrag(e) {
    if (!pointers.delete(e.pointerId) || pointers.size) return
    dagZoom.stage?.classList.remove('panning')
    // The browser sends a click after the drag, which must not open the card under the pointer.
    setTimeout(() => { dragging = false })
  }
  window.addEventListener('pointerup', endDrag)
  window.addEventListener('pointercancel', endDrag)
  window.addEventListener('click', e => {
    if (!dragging || pointers.size) return
    e.preventDefault()
    e.stopPropagation()
  }, true)
  mapEl.addEventListener('dragstart', e => { if (inStage(e)) e.preventDefault() })
  mapEl.addEventListener('focusin', e => {
    if (!inStage(e)) return
    // The browser scrolls the stage to a card that gets the focus. Move the graph instead.
    dagZoom.stage.scrollTo(0, 0)
    dagZoom.viewport.scrollTo(0, 0)
    if (e.target.matches(':focus-visible')) revealCard(e.target)
  })

  zoomInBtn?.addEventListener('click', () => zoomBy(1.25))
  zoomOutBtn?.addEventListener('click', () => zoomBy(1 / 1.25))
  zoomFitBtn?.addEventListener('click', fitDagZoom)

  // =====================================================================
  // Shared Layered DAG Renderer (Modules, Pillar Proofs, Proof Cones)
  // =====================================================================
  function renderInteractiveDag(stage, opts) {
    const {
      accentColor,
      externalIds = [],
      standaloneIds = [],
      edges,
      ranks,
      makeCard,
      makeExternalChip,
      extTitle,
      soloTitle,
      legendHtml,
      selectedId = null,
      reachParents,
      reachChildren,
      canvasClass = '',
    } = opts

    // Break long rows so that the shape of the graph is close to that of the screen, and the text stays large.
    const cardW = 214
    const rowH = 100
    const widest = Math.max(standaloneIds.length, externalIds.length, ...ranks.map(r => r.length))
    const screenH = small.matches ? 1600 : Math.max(320, stage.clientHeight - 60)
    let perRow = widest
    let best = 0
    for (let n = Math.min(4, widest); n <= widest; n++) {
      const rows = [externalIds, standaloneIds, ...ranks].reduce((sum, r) => sum + Math.ceil(r.length / n), 0)
      const scale = Math.min(1, stage.clientWidth / (n * cardW + 70), screenH / (rows * rowH + 40))
      if (scale > best + 0.001) [best, perRow] = [scale, n]
    }
    const rowsOf = row => Array.from({ length: Math.ceil(row.length / perRow) }, (_, i, size = Math.ceil(row.length / Math.ceil(row.length / perRow))) => row.slice(i * size, (i + 1) * size))
    const rowWidth = `${perRow * cardW}px`

    const viewport = document.createElement('div')
    viewport.className = 'pillar-dag-viewport'
    const canvas = document.createElement('div')
    canvas.className = 'pillar-dag-canvas' + (canvasClass ? ' ' + canvasClass : '')
    canvas.style.setProperty('--pillar-accent', accentColor)

    const svg = document.createElementNS(svgNS, 'svg')
    svg.className.baseVal = 'pillar-dag-svg'
    svg.setAttribute('aria-hidden', 'true')
    const defs = document.createElementNS(svgNS, 'defs')
    makeSvgMarker(defs, 'dag-tip', 'var(--edge-tip)')
    makeSvgMarker(defs, 'dag-tip-ext', 'var(--edge-ext)')
    makeSvgMarker(defs, 'dag-tip-prereq', 'var(--plum)')
    makeSvgMarker(defs, 'dag-tip-dep', 'var(--mark-dot)')
    svg.append(defs)
    const edgeLayer = document.createElementNS(svgNS, 'g')
    svg.append(edgeLayer)
    canvas.append(svg)

    const elById = new Map()

    if (externalIds.length) {
      const extBand = document.createElement('div')
      extBand.className = 'ext-strip'
      const extLbl = document.createElement('div')
      extLbl.className = 'ext-strip-label'
      extLbl.textContent = extTitle
      const extRow = document.createElement('div')
      extRow.className = 'ext-strip-chips'
      extRow.style.maxWidth = rowWidth
      for (const id of externalIds) {
        const chip = makeExternalChip(id)
        extRow.append(chip)
        elById.set(id, chip)
      }
      extBand.append(extLbl, extRow)
      canvas.append(extBand)
    }

    if (ranks.length) {
      const ranksWrap = document.createElement('div')
      ranksWrap.className = 'dag-ranks'
      for (const row of ranks.flatMap(rowsOf)) {
        const rankEl = document.createElement('div')
        rankEl.className = 'dag-rank'
        for (const id of row) {
          const card = makeCard(id)
          rankEl.append(card)
          elById.set(id, card)
        }
        ranksWrap.append(rankEl)
      }
      canvas.append(ranksWrap)
    }

    if (standaloneIds.length) {
      const soloBand = document.createElement('div')
      soloBand.className = 'solo-strip'
      const soloLbl = document.createElement('div')
      soloLbl.className = 'solo-strip-label'
      soloLbl.textContent = soloTitle
      const soloRow = document.createElement('div')
      soloRow.className = 'solo-strip-cards'
      soloRow.style.maxWidth = rowWidth
      for (const id of standaloneIds) {
        const card = makeCard(id)
        soloRow.append(card)
        elById.set(id, card)
      }
      soloBand.append(soloLbl, soloRow)
      canvas.append(soloBand)
    }

    viewport.append(canvas)

    const legend = document.createElement('div')
    legend.className = 'dag-legend'
    legend.innerHTML = legendHtml + '<span class="dag-hint pan-hint">Scroll to zoom · Drag to move</span>'
    stage.append(viewport, legend)

    setPanZoom(stage, viewport, canvas)

    const visSet = new Set(elById.keys())
    function collectReach(startId, nextFn) {
      const out = new Set()
      const q = [startId]
      while (q.length) {
        const cur = q.shift()
        for (const nxt of nextFn(cur)) {
          if (visSet.has(nxt) && !out.has(nxt)) {
            out.add(nxt)
            q.push(nxt)
          }
        }
      }
      return out
    }

    let edgePaths = []
    let pinnedId = selectedId && visSet.has(selectedId) ? selectedId : null

    function applyHighlight(focusId) {
      const activeId = focusId ?? pinnedId
      canvas.classList.toggle('dag-focus', Boolean(activeId))
      const prereqs = activeId ? collectReach(activeId, reachParents) : new Set()
      const dependents = activeId ? collectReach(activeId, reachChildren) : new Set()
      for (const [id, el] of elById) {
        el.classList.toggle('mod-selected', id === pinnedId)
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

    state.applySelection = id => {
      pinnedId = id && visSet.has(id) ? id : null
      applyHighlight(null)
    }

    function drawEdges(refit = true) {
      if (!canvas.isConnected) return
      const prevTransform = canvas.style.transform
      canvas.style.transform = 'none'
      svg.setAttribute('width', '0')
      svg.setAttribute('height', '0')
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

      function findClearX(sx, tx, sy, ty, fromId, toId, laneShift) {
        const blockers = allCardBoxes.filter(b =>
          b.id !== fromId && b.id !== toId && b.bottom > sy + 6 && b.top < ty - 6
        )
        if (!blockers.length) return null
        const ctrl = Math.max(18, (ty - sy) * 0.5)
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
      for (const e of edges) {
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
          const cls = 'dag-edge' + (e.external ? ' external' : '') + (e.transitive ? ' transitive' : '')
          path.setAttribute('class', cls)
          path.setAttribute('marker-end', `url(#${e.external ? 'dag-tip-ext' : 'dag-tip'})`)
          edgeLayer.append(path)
          edgePaths.push({ ...e, path })
        })
      }

      if (refit) {
        fitDagZoom()
        revealCard(elById.get(pinnedId))
      } else canvas.style.transform = prevTransform
      applyHighlight(null)
    }

    state.drawFn = () => drawEdges(true)
    requestAnimationFrame(() => drawEdges(true))
    return { elById, applyHighlight }
  }

  function buildBarycenterRanks(ids, parentFn, childFn, tieBreaker) {
    const idSet = new Set(ids)
    const parents = id => parentFn(id).filter(p => idSet.has(p))
    const children = id => childFn(id).filter(c => idSet.has(c))
    const levels = new Map()
    const ancestors = new Map()
    function depth(id, stack = new Set()) {
      if (levels.has(id)) return levels.get(id)
      if (stack.has(id)) return 0
      stack.add(id)
      const ps = parents(id)
      const d = 1 + Math.max(-1, ...ps.map(p => depth(p, stack)))
      stack.delete(id)
      levels.set(id, d)
      ancestors.set(id, new Set(ps.flatMap(q => [q, ...(ancestors.get(q) ?? [])])))
      return d
    }
    const ranks = []
    for (const id of ids) (ranks[depth(id)] ??= []).push(id)
    for (const row of ranks) row.sort(tieBreaker)

    const posOf = new Map()
    const refreshPos = () => {
      posOf.clear()
      ranks.forEach(row => row.forEach((id, i) => posOf.set(id, i)))
    }
    refreshPos()
    for (let pass = 0; pass < 3; pass++) {
      for (let r = 1; r < ranks.length; r++) {
        ranks[r].sort((a, b) => {
          const pa = parents(a).map(x => posOf.get(x)).filter(x => x !== undefined)
          const pb = parents(b).map(x => posOf.get(x)).filter(x => x !== undefined)
          const ba = pa.length ? pa.reduce((s, x) => s + x, 0) / pa.length : posOf.get(a)
          const bb = pb.length ? pb.reduce((s, x) => s + x, 0) / pb.length : posOf.get(b)
          return ba - bb || tieBreaker(a, b)
        })
        refreshPos()
      }
      for (let r = ranks.length - 2; r >= 0; r--) {
        ranks[r].sort((a, b) => {
          const ca = children(a).map(x => posOf.get(x)).filter(x => x !== undefined)
          const cb = children(b).map(x => posOf.get(x)).filter(x => x !== undefined)
          const ba = ca.length ? ca.reduce((s, x) => s + x, 0) / ca.length : posOf.get(a)
          const bb = cb.length ? cb.reduce((s, x) => s + x, 0) / cb.length : posOf.get(b)
          return ba - bb || tieBreaker(a, b)
        })
        refreshPos()
      }
    }
    return { ranks, ancestors, posOf }
  }

  // =====================================================================
  // #modules Views (3-Layer Architecture Map + Pillar Module DAG)
  // =====================================================================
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
    state.applySelection = null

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
    right.append(switcher, makeLink('#proofs', 'Proofs', 'arrow', 'arch-proof-jump', false))
    bar.append(left, right)

    const stage = document.createElement('div')
    stage.className = 'arch-stage'
    const overviewViewport = document.createElement('div')
    overviewViewport.className = 'arch-overview-viewport'
    const canvas = document.createElement('div')
    canvas.className = 'arch-canvas'

    const svg = document.createElementNS(svgNS, 'svg')
    svg.className.baseVal = 'arch-svg'
    svg.setAttribute('aria-hidden', 'true')
    const defs = document.createElementNS(svgNS, 'defs')
    makeSvgMarker(defs, 'arch-tip', 'var(--edge-tip)')
    makeSvgMarker(defs, 'arch-tip-active', 'var(--accent)')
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
        foot.append(metaTxt, makeLink('#modules/' + encodeURIComponent(p.id), 'Explore DAG', 'arrow', 'pillar-open', false))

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
            btn.addEventListener('click', ev => { ev.stopPropagation(); renderBridgeInspector(edge) })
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
    overviewViewport.append(canvas)
    stage.append(overviewViewport)
    modulesView.append(bar, stage)
    setPanZoom(stage, overviewViewport, canvas)

    function drawOverviewEdges() {
      if (modulesView.hidden || state.modPillar !== null) return
      canvas.style.transform = 'none'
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
        const isActive = state.selectedEdge === edgeKey
        let d, lx, ly

        if (spanLayers > 1) {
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
            : Math.min(natW - 20, midRight + gutter)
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
          const oc = bottomOutCounts.get(e.from) ?? 1
          const sx = sb.cx + (oi - (oc - 1) / 2) * Math.min(78, (sb.width * 0.5) / Math.max(1, oc))
          const sy = sb.bottom
          const dy = Math.max(16, landY - sy)
          const ctrl = Math.max(20, dy * 0.5)
          d = `M${sx.toFixed(1)} ${sy.toFixed(1)} C${sx.toFixed(1)} ${(sy + ctrl).toFixed(1)} ${tx.toFixed(1)} ${(landY - ctrl).toFixed(1)} ${tx.toFixed(1)} ${landY.toFixed(1)} V${ty.toFixed(1)}`
          // Wider curves cross the imports from the outer lanes near their
          // midpoints. Put their badges a third of the way along the cubic.
          const t = Math.abs(tx - sx) > sb.width / 2 ? 1 / 3 : 1 / 2
          const w = t * t * (3 - 2 * t)
          lx = sx + w * (tx - sx)
          ly = sy + w * (landY - sy) + 3 * t * (1 - t) * (1 - 2 * t) * ctrl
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
          clearHighlights()
          state.selectedEdge = edgeKey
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

      if (!small.matches) fitDagZoom()
    }

    state.drawFn = drawOverviewEdges
    requestAnimationFrame(drawOverviewEdges)
  }

  function renderPillarModuleDag(pillarId, selectedModId = null) {
    const p = archPillarById.get(pillarId)
    if (!p) { renderArchOverview(); return }
    modulesView.replaceChildren()

    const modSet = new Set(p.modules)
    const extIds = new Set()
    for (const id of p.modules) {
      for (const dep of graphData.nodes[id]?.[5] ?? []) {
        if (!modSet.has(dep) && arch.meta[dep]?.role === 'theory') extIds.add(dep)
      }
    }
    const internalParents = id => (graphData.nodes[id]?.[5] ?? []).filter(dep => modSet.has(dep))
    const internalChildren = id => (graphData.nodes[id]?.[6] ?? []).filter(u => modSet.has(u))
    const extParents = id => (graphData.nodes[id]?.[5] ?? []).filter(dep => extIds.has(dep))

    const connected = []
    const standalone = []
    for (const id of p.modules) {
      if (internalParents(id).length || internalChildren(id).length || extParents(id).length) connected.push(id)
      else standalone.push(id)
    }
    standalone.sort((a, b) => (arch.meta[a].shortLabel || '').localeCompare(arch.meta[b].shortLabel || '', 'en'))

    const tie = (a, b) => (arch.meta[a].subgroup || '').localeCompare(arch.meta[b].subgroup || '', 'en')
      || (arch.meta[a].shortLabel || '').localeCompare(arch.meta[b].shortLabel || '', 'en')
    const { ranks, ancestors, posOf } = buildBarycenterRanks(connected, internalParents, internalChildren, tie)

    const extList = [...extIds].sort((a, b) => {
      const ca = (graphData.nodes[a]?.[6] ?? []).filter(u => posOf.has(u)).map(u => posOf.get(u))
      const cb = (graphData.nodes[b]?.[6] ?? []).filter(u => posOf.has(u)).map(u => posOf.get(u))
      const ba = ca.length ? ca.reduce((s, x) => s + x, 0) / ca.length : 0
      const bb = cb.length ? cb.reduce((s, x) => s + x, 0) / cb.length : 0
      return ba - bb || (arch.meta[a]?.shortLabel || '').localeCompare(arch.meta[b]?.shortLabel || '', 'en')
    })

    const edges = []
    for (const id of connected) {
      const ps = internalParents(id)
      for (const q of ps.filter(q => !ps.some(r => ancestors.get(r).has(q)))) edges.push({ from: q, to: id, external: false })
      for (const dep of extParents(id)) edges.push({ from: dep, to: id, external: true })
    }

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
    right.append(switcher)
    if (graphData.pillars['pillar-' + pillarId]) {
      right.append(makeLink('#' + graphData.pillars['pillar-' + pillarId], 'Proofs', 'arrow', 'arch-proof-jump', false))
    }
    bar.append(left, right)

    const stage = document.createElement('div')
    stage.className = 'arch-stage pillar-dag-stage'
    modulesView.append(bar, stage)

    renderInteractiveDag(stage, {
      accentColor: p.color,
      externalIds: extList,
      standaloneIds: standalone,
      edges,
      ranks,
      selectedId: selectedModId,
      extTitle: `External prerequisites from other pillars (${extList.length})`,
      soloTitle: `Standalone modules in ${p.title} (${standalone.length} · no internal imports)`,
      legendHtml: '<span><i class="swatch prereq"></i>Imports</span><span><i class="swatch dep"></i>Imported by</span><span><i class="swatch ext"></i>External pillar import</span><span class="dag-hint">Hover to trace · Click to inspect</span>',
      reachParents: id => graphData.nodes[id]?.[5] ?? [],
      reachChildren: id => graphData.nodes[id]?.[6] ?? [],
      makeExternalChip: id => {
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
        return a
      },
      makeCard: id => {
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
        return a
      },
    })
  }

  // =====================================================================
  // #proofs Workbench (Persistent Left Sidebar + Clean Ivory Proof Stage)
  // =====================================================================
  function theoremLabel(id) {
    const pm = proofsData.meta[id]
    if (!pm) return graphData.nodes[id]?.[1] ?? id
    return state.proofLabels === 'lean' ? pm.leanName : pm.title
  }

  function formatProofMod(pm) {
    if (!pm) return ''
    const name = pm.subgroup ? `${pm.subgroup} · ${pm.moduleLabel}` : pm.moduleLabel
    return pm.pillar === 'Examples' ? `Example · ${name}` : name
  }

  /** Where a theorem is, for a small label: the number of its section and its module. */
  function formatPlace(pm) {
    const num = sectionById.get(pm.section)?.num
    return num ? `${num} · ${formatProofMod(pm)}` : formatProofMod(pm)
  }

  let proofsMainEl = null
  let proofsSidebarEl = null
  let proofsSearchInput = null
  let proofsSidebarBody = null

  function ensureProofsShell() {
    if (proofsSidebarEl && proofsMainEl && proofsSidebarEl.isConnected) return
    proofsView.replaceChildren()
    proofsSidebarEl = document.createElement('aside')
    proofsSidebarEl.className = 'proofs-sidebar'
    proofsSidebarEl.setAttribute('aria-label', 'Proof explorer navigation')

    const searchWrap = document.createElement('div')
    searchWrap.className = 'ps-search-wrap'
    const searchIcon = makeIcon('search', 15)
    proofsSearchInput = document.createElement('input')
    proofsSearchInput.type = 'search'
    proofsSearchInput.className = 'ps-search'
    proofsSearchInput.placeholder = `Search ${totalTheorems} theorems…`
    proofsSearchInput.setAttribute('aria-label', 'Search all theorems')
    proofsSearchInput.addEventListener('input', () => {
      state.proofSearch = proofsSearchInput.value
      renderProofsSidebar()
    })
    proofsSearchInput.addEventListener('keydown', e => {
      if (e.key === 'Enter') {
        const first = proofsSidebarBody?.querySelector('.ps-result')
        if (first) {
          const target = decodeHash(first.getAttribute('href').slice(1))
          if (target === decodeHash(location.hash.slice(1))) selectRoute()
          else location.hash = encodeURIComponent(target)
        }
      } else if (e.key === 'Escape' && state.proofSearch) {
        state.proofSearch = ''
        proofsSearchInput.value = ''
        renderProofsSidebar()
      }
    })
    searchWrap.append(searchIcon, proofsSearchInput)

    proofsSidebarBody = document.createElement('div')
    proofsSidebarBody.className = 'ps-body'
    proofsSidebarEl.append(searchWrap, proofsSidebarBody)

    proofsMainEl = document.createElement('div')
    proofsMainEl.className = 'proofs-main'
    proofsView.append(proofsSidebarEl, proofsMainEl)
  }

  function renderProofsSidebar() {
    ensureProofsShell()
    const activeSection = state.proofConeId ? proofsData.meta[state.proofConeId]?.section : state.proofSection
    const activeChapter = state.proofConeId ? sectionById.get(activeSection)?.chapter.id : state.proofChapter

    if (proofsSearchInput && document.activeElement !== proofsSearchInput && proofsSearchInput.value !== state.proofSearch) {
      proofsSearchInput.value = state.proofSearch
    }

    const body = proofsSidebarBody
    const prevScroll = body.scrollTop
    body.replaceChildren()
    const q = state.proofSearch.trim().toLowerCase()

    if (q) {
      const matches = []
      for (const [id, pm] of Object.entries(proofsData.meta)) {
        const titleL = pm.title.toLowerCase()
        const leanL = pm.leanName.toLowerCase()
        const section = sectionById.get(pm.section)
        const hay = `${titleL} ${leanL} ${pm.subgroup} ${pm.moduleLabel} ${pm.pillar} ${section ? `${section.title} ${section.chapter.title}` : ''}`.toLowerCase()
        if (!hay.includes(q)) continue
        const score = (titleL.startsWith(q) || leanL === q ? 4 : titleL.includes(q) || leanL.includes(q) ? 2 : 0) + (pm.headline ? 1 : 0)
        matches.push([id, pm, score])
      }
      matches.sort((a, b) => (b[2] - a[2]) || a[1].title.localeCompare(b[1].title, 'en'))
      const countHdr = document.createElement('div')
      countHdr.className = 'ps-section-label'
      countHdr.textContent = matches.length ? `${matches.length} matching theorem${matches.length === 1 ? '' : 's'}` : 'No theorems match'
      body.append(countHdr)

      const list = document.createElement('div')
      list.className = 'ps-search-results'
      for (const [id, pm] of matches.slice(0, 40)) {
        const a = document.createElement('a')
        a.className = 'ps-result' + (state.selectedId === id ? ' active' : '')
        a.href = '#' + encodeURIComponent(id)
        a.style.setProperty('--pillar-accent', arch.accents[pm.pillar] ?? '#4d227a')
        const top = document.createElement('span')
        top.className = 'ps-result-title'
        top.textContent = (pm.headline ? '★ ' : '') + pm.title
        const sub = document.createElement('small')
        sub.textContent = formatPlace(pm)
        a.append(top, sub)
        list.append(a)
      }
      body.append(list)
      body.scrollTop = prevScroll
      return
    }

    const homeLink = document.createElement('a')
    homeLink.href = '#proofs'
    homeLink.className = 'ps-atlas-link' + (!state.proofAtlas && !state.proofChapter && !state.proofConeId ? ' active' : '')
    homeLink.append(makeIcon('graph', 15), document.createTextNode('Overview graph'))
    body.append(homeLink)

    // Landmark Atlas link
    const atlasLink = document.createElement('a')
    atlasLink.href = '#atlas'
    atlasLink.className = 'ps-atlas-link' + (state.proofAtlas && !state.proofConeId ? ' active' : '')
    atlasLink.innerHTML = '<span class="ps-star">★</span><span>Theorem Atlas</span>'
    const badge = document.createElement('small')
    badge.textContent = String(totalTheorems)
    atlasLink.append(badge)
    body.append(atlasLink)

    // Chapters and sections of the blueprint
    const chaptersHdr = document.createElement('div')
    chaptersHdr.className = 'ps-section-label'
    chaptersHdr.textContent = 'Chapters'
    body.append(chaptersHdr)

    const counted = (a, x) => {
      const count = document.createElement('small')
      count.textContent = `${x.headlineCount}/${x.total}`
      count.title = `${x.headlineCount} headline / ${x.total} total theorems`
      a.append(count)
    }
    for (const c of proofsData.chapters) {
      const open = activeChapter === c.id
      const group = document.createElement('div')
      group.className = 'ps-pillar-group' + (open ? ' open' : '')
      const link = document.createElement('a')
      link.href = chapterHash(c)
      link.className = 'ps-pillar-link' + (open && !activeSection ? ' active' : '')
      link.style.setProperty('--pillar-accent', c.color)
      const num = document.createElement('span')
      num.className = 'ps-num'
      num.textContent = c.num || '–'
      const name = document.createElement('span')
      name.textContent = c.title
      link.append(num, name)
      counted(link, c)
      group.append(link)

      if (open) {
        const list = document.createElement('div')
        list.className = 'ps-mod-list'
        for (const s of c.sections) {
          const a = document.createElement('a')
          a.href = sectionHash(sectionById.get(s.id))
          a.className = 'ps-mod-link' + (activeSection === s.id ? ' active' : '')
          a.style.setProperty('--pillar-accent', c.color)
          const title = document.createElement('span')
          title.textContent = numbered(s)
          a.append(title)
          counted(a, s)
          list.append(a)
        }
        group.append(list)
      }
      body.append(group)
    }

    // Quick landmark proof chains
    if (proofsData.landmarks?.length) {
      const lmHdr = document.createElement('div')
      lmHdr.className = 'ps-section-label'
      lmHdr.textContent = 'Landmark proof chains'
      body.append(lmHdr)
      const lmList = document.createElement('div')
      lmList.className = 'ps-landmarks'
      for (const id of proofsData.landmarks) {
        const pm = proofsData.meta[id]
        if (!pm) continue
        const a = document.createElement('a')
        a.href = '#' + encodeURIComponent(id)
        a.className = 'ps-landmark-link' + (state.proofConeId === id ? ' active' : '')
        a.style.setProperty('--pillar-accent', arch.accents[pm.pillar] ?? '#4d227a')
        const dot = document.createElement('i')
        dot.className = 'ps-dot'
        dot.style.setProperty('--pillar-accent', arch.accents[pm.pillar] ?? '#4d227a')
        const t = document.createElement('span')
        t.textContent = pm.title
        a.append(dot, t)
        lmList.append(a)
      }
      body.append(lmList)
    }
    body.scrollTop = prevScroll
  }

  // Editorial Theorem Atlas (completely distinct from #modules 3-layer pyramid!)
  function renderProofsAtlas() {
    ensureProofsShell()
    renderProofsSidebar()
    proofsMainEl.replaceChildren()
    state.applySelection = null
    state.drawFn = null
    setPanZoom(null, null, null)

    const totalHeadlines = proofsData.chapters.reduce((n, c) => n + c.headlineCount, 0)

    const wrap = document.createElement('div')
    wrap.className = 'atlas-wrap'

    // Clean plum-tinted editorial header
    const hero = document.createElement('header')
    hero.className = 'atlas-hero'
    const heroText = document.createElement('div')
    const h2 = document.createElement('h2')
    h2.textContent = 'Theorem Proof Atlas'
    const sub = document.createElement('p')
    sub.textContent = `${totalTheorems} proved Lean 4 theorems (${totalHeadlines} headline results audited against standard axioms), in the chapters of the blueprint. Pick a landmark chain below, or a chapter and a section on the left.`
    heroText.append(h2, sub)
    const modJump = makeLink('#modules', 'Module architecture', 'arrow', 'arch-proof-jump', false)
    hero.append(heroText, modJump)
    wrap.append(hero)

    // Flagship Proof Chains showcase
    if (proofsData.landmarks?.length) {
      const lmSec = document.createElement('section')
      lmSec.className = 'atlas-section'
      const lmTitle = document.createElement('h3')
      lmTitle.className = 'atlas-section-title'
      lmTitle.textContent = 'Flagship proof chains'
      const lmGrid = document.createElement('div')
      lmGrid.className = 'landmark-grid'
      for (const id of proofsData.landmarks.slice(0, 6)) {
        const pm = proofsData.meta[id]
        if (!pm) continue
        const a = document.createElement('a')
        a.className = 'landmark-card'
        a.href = '#' + encodeURIComponent(id)
        a.style.setProperty('--pillar-accent', arch.accents[pm.pillar] ?? '#4d227a')
        const top = document.createElement('div')
        top.className = 'landmark-card-top'
        const tag = document.createElement('small')
        tag.textContent = formatPlace(pm)
        const star = document.createElement('span')
        star.className = 'headline-star'
        star.textContent = '★'
        top.append(tag, star)
        const title = document.createElement('strong')
        title.textContent = pm.title
        const foot = document.createElement('span')
        foot.className = 'landmark-card-foot'
        foot.append('Trace proof chain ', makeIcon('arrow', 13))
        a.append(top, title, foot)
        lmGrid.append(a)
      }
      lmSec.append(lmTitle, lmGrid)
      wrap.append(lmSec)
    }

    // 2-column catalog of the chapters (distinct from #modules pyramid)
    const catSec = document.createElement('section')
    catSec.className = 'atlas-section'
    const catTitle = document.createElement('h3')
    catTitle.className = 'atlas-section-title'
    catTitle.textContent = 'Browse proof graphs by chapter'
    const catGrid = document.createElement('div')
    catGrid.className = 'atlas-grid'

    for (const p of proofsData.chapters) {
      const card = document.createElement('article')
      card.className = 'atlas-card'
      card.style.setProperty('--pillar-accent', p.color)

      const head = document.createElement('div')
      head.className = 'atlas-card-head'
      const titleLink = document.createElement('a')
      titleLink.className = 'atlas-card-title'
      titleLink.href = chapterHash(p)
      titleLink.textContent = p.num ? `${p.num}. ${p.title}` : p.title
      const badge = document.createElement('span')
      badge.className = 'atlas-card-meta'
      badge.textContent = `${p.headlineCount} headline · ${p.total} total`
      head.append(titleLink, badge)

      const list = document.createElement('ul')
      list.className = 'atlas-thm-list'
      for (const tid of p.featured) {
        const pm = proofsData.meta[tid]
        const li = document.createElement('li')
        const a = document.createElement('a')
        a.href = '#' + encodeURIComponent(tid)
        const star = document.createElement('span')
        star.className = 'atlas-glyph'
        star.textContent = pm.headline ? '★' : '⊢'
        const t = document.createElement('span')
        t.className = 'atlas-thm-name'
        t.textContent = pm.title
        const m = document.createElement('small')
        m.textContent = formatPlace(pm)
        a.append(star, t, m)
        li.append(a)
        list.append(li)
      }

      const foot = document.createElement('div')
      foot.className = 'atlas-card-foot'
      const modCount = document.createElement('span')
      modCount.textContent = countLabel(p.sections.length, p.num ? 'section' : 'module')
      const openBtn = makeLink(chapterHash(p), 'Open chapter', 'arrow', 'pillar-open', false)
      foot.append(modCount, openBtn)

      card.append(head, list, foot)
      catGrid.append(card)
    }

    catSec.append(catTitle, catGrid)
    wrap.append(catSec)
    proofsMainEl.append(wrap)
  }

  function buildTheoremEdges(visibleIds, allowTransitive) {
    const visSet = new Set(visibleIds)
    const directParents = new Map()
    const transitiveParents = new Map()
    const extIds = new Set()
    const extParentsByNode = new Map()

    for (const id of visibleIds) {
      const directs = new Set()
      const indirects = new Set()
      const exts = new Set()
      const immediate = (graphData.nodes[id]?.[5] ?? []).filter(p => proofsData.meta[p])
      for (const p of immediate) {
        if (visSet.has(p)) directs.add(p)
        else if (!allowTransitive) {
          exts.add(p)
          extIds.add(p)
        }
      }
      if (allowTransitive) {
        const seen = new Set([id])
        const queue = [...immediate]
        while (queue.length) {
          const cur = queue.shift()
          if (seen.has(cur)) continue
          seen.add(cur)
          if (visSet.has(cur)) {
            if (!directs.has(cur)) indirects.add(cur)
            continue
          }
          const cm = proofsData.meta[cur]
          if (cm && cm.pillar !== proofsData.meta[id]?.pillar && cm.headline) {
            exts.add(cur)
            extIds.add(cur)
            continue
          }
          for (const next of graphData.nodes[cur]?.[5] ?? []) {
            if (proofsData.meta[next] && !seen.has(next)) queue.push(next)
          }
        }
      }
      directParents.set(id, [...directs])
      transitiveParents.set(id, [...indirects])
      extParentsByNode.set(id, [...exts])
    }
    return { directParents, transitiveParents, extIds: [...extIds], extParentsByNode }
  }

  // Level 2: Pillar or Single-Module Proof DAG
  const blueprintLink = hash => makeLink(blueprintGraph + hash, 'Blueprint graph', 'arrow', 'arch-proof-jump', false)

  // Level 1: the chapters and what they use from each other
  function renderOverview() {
    renderMap({
      title: 'Overview',
      color: '#4d227a',
      stats: `${proofsData.chapters.filter(c => c.num).length} chapters · ${countLabel(totalTheorems, 'theorem')}`,
      nodes: proofsData.chapters,
      uses: proofsData.uses,
      blueprintHash: '',
      soloTitle: 'Chapters without links to the others',
      hint: 'Click a chapter to open it',
      hashOf: chapterHash,
    })
  }

  // Level 2: the sections of a chapter and what they use from each other
  function renderChapter(chapterId) {
    const c = chapterById.get(chapterId)
    renderMap({
      title: numbered(c),
      color: c.color,
      stats: `${countLabel(c.sections.length, c.num ? 'section' : 'module')} · ${countLabel(c.total, 'theorem')}`,
      nodes: c.sections,
      uses: c.uses,
      blueprintHash: c.num ? chapterHash(c) : null,
      soloTitle: c.num ? 'Sections without links to the others' : 'Modules that the blueprint does not mention yet',
      hint: `Click a ${c.num ? 'section' : 'module'} to open it`,
      hashOf: s => sectionHash(sectionById.get(s.id)),
      back: true,
    })
  }

  /** Draws chapters or sections as cards, with an arrow from each one to those that use it. */
  function renderMap({ title: mapTitle, color, stats: mapStats, nodes, uses, blueprintHash, soloTitle, hint, hashOf, back = false }) {
    const nodeById = new Map(nodes.map(n => [n.id, n]))
    ensureProofsShell()
    renderProofsSidebar()
    proofsMainEl.replaceChildren()

    const ids = nodes.map(n => n.id)
    const parents = new Map(ids.map(id => [id, uses.filter(([, to]) => to === id).map(([from]) => from)]))
    const children = new Map(ids.map(id => [id, uses.filter(([from]) => from === id).map(([, to]) => to)]))
    const parentFn = id => parents.get(id)
    const childFn = id => children.get(id)
    const connected = ids.filter(id => parentFn(id).length || childFn(id).length)
    const { ranks, ancestors } = buildBarycenterRanks(connected, parentFn, childFn, (a, b) => ids.indexOf(a) - ids.indexOf(b))
    const edges = connected.flatMap(id => parentFn(id)
      .filter(q => !parentFn(id).some(r => ancestors.get(r)?.has(q)))
      .map(q => ({ from: q, to: id, external: false, transitive: false })))

    const bar = document.createElement('div')
    bar.className = 'arch-bar proofs-workbench-bar'
    const left = document.createElement('div')
    left.className = 'arch-bar-left'
    if (back) {
      const up = document.createElement('a')
      up.className = 'arch-back'
      up.href = '#proofs'
      up.append(makeIcon('back', 14), document.createTextNode(' Overview'))
      const sep = document.createElement('span')
      sep.className = 'arch-sep'
      sep.textContent = '/'
      left.append(up, sep)
    }
    const crumb = document.createElement('span')
    crumb.className = 'arch-crumb'
    crumb.style.setProperty('--pillar-accent', color)
    crumb.textContent = mapTitle
    const stats = document.createElement('span')
    stats.className = 'arch-stats'
    stats.textContent = mapStats
    left.append(crumb, stats)
    bar.append(left)
    if (blueprintHash !== null) {
      const controls = document.createElement('div')
      controls.className = 'proof-controls'
      controls.append(blueprintLink(blueprintHash))
      bar.append(controls)
    }

    const stage = document.createElement('div')
    stage.className = 'arch-stage pillar-dag-stage proofs-dag-stage'
    proofsMainEl.append(bar, stage)

    renderInteractiveDag(stage, {
      accentColor: color,
      standaloneIds: ids.filter(id => !connected.includes(id)),
      edges,
      ranks,
      canvasClass: 'proofs-dag-canvas',
      soloTitle,
      legendHtml: `<span><i class="swatch prereq"></i>Uses</span><span><i class="swatch dep"></i>Used by</span><span class="dag-hint">Main links only · Hover to trace · ${hint}</span>`,
      reachParents: parentFn,
      reachChildren: childFn,
      makeCard: id => {
        const s = nodeById.get(id)
        const a = document.createElement('a')
        a.className = 'mod-card section-card'
        a.href = hashOf(s)
        if (s.color) a.style.setProperty('--pillar-accent', s.color)
        const head = document.createElement('small')
        head.textContent = [s.num, `${s.headlineCount} headline`, countLabel(s.total, 'theorem')].filter(Boolean).join(' · ')
        const title = document.createElement('strong')
        title.textContent = s.title
        a.append(head, title)
        return a
      },
    })
  }

  // Level 3: the theorems of a section
  function renderSection(sectionId, selectedId = null) {
    const p = sectionById.get(sectionId)
    ensureProofsShell()
    renderProofsSidebar()
    proofsMainEl.replaceChildren()

    const activeModObj = state.proofModule !== 'ALL' ? p.modules.find(m => m.id === state.proofModule) : null
    const modFiltered = Boolean(activeModObj)
    const effectiveScope = modFiltered ? 'all' : (p.headlineCount ? state.proofScope : 'all')

    let primaryAll = p.theorems.filter(id => !modFiltered || proofsData.meta[id].moduleId === state.proofModule)
    if (effectiveScope === 'headline') {
      primaryAll = primaryAll.filter(id => proofsData.meta[id].headline)
    }

    const allowTransitive = effectiveScope === 'headline'
    const { directParents, transitiveParents, extIds, extParentsByNode } = buildTheoremEdges(primaryAll, allowTransitive)

    const allVisParents = id => [...(directParents.get(id) ?? []), ...(transitiveParents.get(id) ?? [])]
    const visChildrenMap = new Map(primaryAll.map(id => [id, []]))
    for (const id of primaryAll) {
      for (const par of allVisParents(id)) visChildrenMap.get(par)?.push(id)
    }
    const allVisChildren = id => visChildrenMap.get(id) ?? []

    const connected = []
    const standalone = []
    for (const id of primaryAll) {
      if (allVisParents(id).length || allVisChildren(id).length || (extParentsByNode.get(id)?.length ?? 0)) connected.push(id)
      else standalone.push(id)
    }

    const tie = (a, b) => (proofsData.meta[a].moduleLabel || '').localeCompare(proofsData.meta[b].moduleLabel || '', 'en')
      || theoremLabel(a).localeCompare(theoremLabel(b), 'en')
    const { ranks, ancestors, posOf } = buildBarycenterRanks(connected, allVisParents, allVisChildren, tie)
    standalone.sort(tie)

    const extConsumers = new Map(extIds.map(e => [e, []]))
    for (const id of connected) {
      for (const ex of extParentsByNode.get(id) ?? []) extConsumers.get(ex)?.push(id)
    }
    const sortedExt = [...extIds].sort((a, b) => {
      const ca = (extConsumers.get(a) ?? []).filter(u => posOf.has(u)).map(u => posOf.get(u))
      const cb = (extConsumers.get(b) ?? []).filter(u => posOf.has(u)).map(u => posOf.get(u))
      const ba = ca.length ? ca.reduce((s, x) => s + x, 0) / ca.length : 0
      const bb = cb.length ? cb.reduce((s, x) => s + x, 0) / cb.length : 0
      return ba - bb || theoremLabel(a).localeCompare(theoremLabel(b), 'en')
    })

    const edges = []
    for (const id of connected) {
      const directs = new Set(directParents.get(id) ?? [])
      const ps = allVisParents(id)
      const reduced = ps.filter(q => !ps.some(r => ancestors.get(r)?.has(q)))
      for (const q of reduced) edges.push({ from: q, to: id, external: false, transitive: !directs.has(q) })
      for (const ex of extParentsByNode.get(id) ?? []) edges.push({ from: ex, to: id, external: true, transitive: false })
    }

    // Workbench subbar (plum-tinted, distinct from #modules white bar)
    const bar = document.createElement('div')
    bar.className = 'arch-bar proofs-workbench-bar'

    const left = document.createElement('div')
    left.className = 'arch-bar-left'
    const back = document.createElement('a')
    back.className = 'arch-back'
    back.href = chapterHash(p.chapter)
    back.title = numbered(p.chapter)
    back.append(makeIcon('back', 14), document.createTextNode(p.chapter.num ? ` Chapter ${p.chapter.num}` : ' ' + p.chapter.title))
    const sep = document.createElement('span')
    sep.className = 'arch-sep'
    sep.textContent = '/'
    const crumb = document.createElement('span')
    crumb.className = 'arch-crumb'
    crumb.style.setProperty('--pillar-accent', p.chapter.color)
    crumb.textContent = numbered(p)
    const stats = document.createElement('span')
    stats.className = 'arch-stats'
    stats.textContent = `${primaryAll.length} shown · ${p.total} total`
    left.append(back, sep, crumb, stats)

    const controls = document.createElement('div')
    controls.className = 'proof-controls'

    if (p.modules.length > 1) {
      const filter = document.createElement('select')
      filter.className = 'module-filter'
      filter.setAttribute('aria-label', 'Module')
      filter.add(new Option(`All ${p.modules.length} modules`, 'ALL'))
      for (const m of p.modules) filter.add(new Option(`${m.subgroup ? m.subgroup + ' · ' : ''}${m.label} (${m.total})`, m.id))
      filter.value = modFiltered ? state.proofModule : 'ALL'
      filter.addEventListener('change', () => {
        state.proofModule = filter.value
        renderSection(sectionId, state.selectedId)
        proofsMainEl.querySelector('.module-filter').focus()
      })
      controls.append(filter)
    }

    if (!modFiltered && p.headlineCount > 0 && p.headlineCount < p.total) {
      const seg = document.createElement('div')
      seg.className = 'seg-toggle'
      for (const [val, lbl] of [['headline', `Headline (${p.headlineCount})`], ['all', `All (${p.total})`]]) {
        const b = document.createElement('button')
        b.type = 'button'
        b.className = effectiveScope === val ? 'active' : ''
        b.textContent = lbl
        b.addEventListener('click', () => {
          state.proofScope = val
          renderSection(sectionId, state.selectedId)
        })
        seg.append(b)
      }
      controls.append(seg)
    }

    const lblSeg = document.createElement('div')
    lblSeg.className = 'seg-toggle'
    for (const [val, lbl] of [['human', 'Human'], ['lean', 'Lean']]) {
      const b = document.createElement('button')
      b.type = 'button'
      b.className = state.proofLabels === val ? 'active' : ''
      b.textContent = lbl
      b.addEventListener('click', () => {
        state.proofLabels = val
        renderSection(sectionId, state.selectedId)
      })
      lblSeg.append(b)
    }
    controls.append(lblSeg)

    if (p.num) controls.append(blueprintLink(sectionHash(p)))

    bar.append(left, controls)

    const stage = document.createElement('div')
    stage.className = 'arch-stage pillar-dag-stage proofs-dag-stage'
    proofsMainEl.append(bar, stage)

    const visParLookup = new Map()
    const visChLookup = new Map()
    for (const e of edges) {
      if (!visParLookup.has(e.to)) visParLookup.set(e.to, [])
      visParLookup.get(e.to).push(e.from)
      if (!visChLookup.has(e.from)) visChLookup.set(e.from, [])
      visChLookup.get(e.from).push(e.to)
    }

    const legendBits = [
      '<span><i class="swatch prereq"></i>Depends on</span>',
      '<span><i class="swatch dep"></i>Used by</span>',
      allowTransitive ? '<span><i class="swatch trans"></i>Via helper lemmas</span>' : '',
      sortedExt.length ? '<span><i class="swatch ext"></i>External theorem</span>' : '',
      '<span class="dag-hint">★ Headline · ⊢ Lemma · Hover to trace</span>',
    ].filter(Boolean).join('')

    renderInteractiveDag(stage, {
      accentColor: p.color,
      externalIds: sortedExt,
      standaloneIds: standalone,
      edges,
      ranks,
      selectedId,
      canvasClass: 'proofs-dag-canvas',
      extTitle: `Prerequisites from other ${modFiltered ? 'modules' : 'sections'} (${sortedExt.length})`,
      soloTitle: `Standalone results in this view (${standalone.length} · click to trace full chain)`,
      legendHtml: legendBits,
      reachParents: id => visParLookup.get(id) ?? [],
      reachChildren: id => visChLookup.get(id) ?? [],
      makeExternalChip: id => {
        const pm = proofsData.meta[id]
        const a = document.createElement('a')
        a.className = 'ext-chip thm-ext-chip'
        a.href = '#' + encodeURIComponent(id)
        a.style.setProperty('--pillar-accent', arch.accents[pm?.pillar] ?? '#4d227a')
        a.title = id
        const sm = document.createElement('small')
        sm.textContent = pm ? formatPlace(pm) : 'External'
        const title = document.createElement('span')
        title.textContent = theoremLabel(id)
        a.append(sm, title)
        return a
      },
      makeCard: id => {
        const pm = proofsData.meta[id]
        const a = document.createElement('a')
        a.className = 'mod-card thm-pill-card' + (pm.headline ? ' is-headline' : ' is-helper') + (state.proofLabels === 'lean' ? ' is-lean-name' : '')
        a.href = '#' + encodeURIComponent(id)
        a.title = `${pm.title}\n${id}`
        // Worked examples and general lemmas keep their own color inside a chapter.
        if (['Examples', 'MathlibExtras'].includes(pm.pillar)) a.style.setProperty('--pillar-accent', arch.accents[pm.pillar])
        const head = document.createElement('div')
        head.className = 'thm-card-top'
        const glyph = document.createElement('span')
        glyph.className = pm.headline ? 'thm-glyph headline' : 'thm-glyph'
        glyph.textContent = pm.headline ? '★' : '⊢'
        const modTag = document.createElement('small')
        modTag.className = 'thm-mod-tag'
        modTag.textContent = formatProofMod(pm)
        head.append(glyph, modTag)
        const title = document.createElement('strong')
        title.textContent = theoremLabel(id)
        a.append(head, title)
        return a
      },
    })
  }

  // Level 4: Isolated Proof Cone DAG (inside the same Proofs Workbench!)
  function renderProofCone(key) {
    const entry = graphData.nodes[key]
    if (!entry) { renderProofsAtlas(); return }
    state.proofConeId = key
    ensureProofsShell()
    renderProofsSidebar()
    proofsMainEl.replaceChildren()

    const subIds = new Set([key])
    const queue = [key]
    while (queue.length) {
      const cur = queue.shift()
      for (const dep of graphData.nodes[cur]?.[5] ?? []) {
        if (graphData.nodes[dep] && !subIds.has(dep)) {
          subIds.add(dep)
          queue.push(dep)
        }
      }
    }
    for (const u of graphData.nodes[key]?.[6] ?? []) {
      if (graphData.nodes[u]) subIds.add(u)
    }

    const ids = [...subIds]
    const parentFn = id => (graphData.nodes[id]?.[5] ?? []).filter(p => subIds.has(p))
    const childFn = id => (graphData.nodes[id]?.[6] ?? []).filter(c => subIds.has(c))
    const tie = (a, b) => (proofsData.meta[a]?.pillar ?? '').localeCompare(proofsData.meta[b]?.pillar ?? '', 'en')
      || theoremLabel(a).localeCompare(theoremLabel(b), 'en')
    const { ranks, ancestors } = buildBarycenterRanks(ids, parentFn, childFn, tie)

    const edges = []
    for (const id of ids) {
      const ps = parentFn(id)
      for (const q of ps.filter(q => !ps.some(r => ancestors.get(r)?.has(q)))) {
        edges.push({ from: q, to: id, external: false, transitive: false })
      }
    }

    const pm = proofsData.meta[key]
    const accent = arch.accents[pm?.pillar] ?? '#4d227a'
    const paper = arch.meta[pm?.moduleId]?.role === 'paper'
    const home = sectionById.get(pm?.section)
    const backHref = paper ? 'papers.html#' + encodeURIComponent(key)
      : home ? sectionHash(home) : '#proofs'
    const backText = paper ? 'Paper results' : home ? `Back to ${home.num || home.title}` : 'Overview graph'

    const bar = document.createElement('div')
    bar.className = 'arch-bar proofs-workbench-bar'
    const left = document.createElement('div')
    left.className = 'arch-bar-left'
    const back = document.createElement('a')
    back.className = 'arch-back'
    back.href = backHref
    back.append(makeIcon('back', 14), document.createTextNode(' ' + backText))
    const sep = document.createElement('span')
    sep.className = 'arch-sep'
    sep.textContent = '/'
    const crumb = document.createElement('span')
    crumb.className = 'arch-crumb'
    crumb.style.setProperty('--pillar-accent', accent)
    crumb.textContent = 'Proof chain: ' + theoremLabel(key)
    const stats = document.createElement('span')
    stats.className = 'arch-stats'
    stats.textContent = `${ids.length} declarations`
    left.append(back, sep, crumb, stats)

    const right = document.createElement('div')
    right.className = 'proof-controls'
    const lblSeg = document.createElement('div')
    lblSeg.className = 'seg-toggle'
    for (const [val, lbl] of [['human', 'Human'], ['lean', 'Lean']]) {
      const b = document.createElement('button')
      b.type = 'button'
      b.className = state.proofLabels === val ? 'active' : ''
      b.textContent = lbl
      b.addEventListener('click', () => {
        state.proofLabels = val
        renderProofCone(key)
      })
      lblSeg.append(b)
    }
    right.append(lblSeg)
    bar.append(left, right)

    const stage = document.createElement('div')
    stage.className = 'arch-stage pillar-dag-stage proofs-dag-stage'
    proofsMainEl.append(bar, stage)

    renderInteractiveDag(stage, {
      accentColor: accent,
      edges,
      ranks,
      selectedId: key,
      canvasClass: 'proofs-dag-canvas',
      legendHtml: '<span><i class="swatch prereq"></i>Prerequisites</span><span><i class="swatch dep"></i>Direct dependents</span><span class="dag-hint">Hover to trace · Click any node to inspect</span>',
      reachParents: parentFn,
      reachChildren: childFn,
      makeCard: id => {
        const nodeEntry = graphData.nodes[id]
        const tm = proofsData.meta[id]
        const cardAccent = arch.accents[tm?.pillar] ?? '#6c657a'
        const a = document.createElement('a')
        a.className = 'mod-card thm-pill-card' + (tm?.headline ? ' is-headline' : ' is-helper') + (state.proofLabels === 'lean' ? ' is-lean-name' : '')
        a.style.setProperty('--pillar-accent', cardAccent)
        a.href = '#' + encodeURIComponent(id)
        a.title = `${nodeEntry[1]}\n${id}`
        const head = document.createElement('div')
        head.className = 'thm-card-top'
        const glyph = document.createElement('span')
        glyph.className = tm?.headline ? 'thm-glyph headline' : 'thm-glyph'
        glyph.textContent = tm?.headline ? '★' : (tm ? '⊢' : '◦')
        const tag = document.createElement('small')
        tag.className = 'thm-mod-tag'
        tag.textContent = tm ? formatPlace(tm) : nodeEntry[0]
        head.append(glyph, tag)
        const title = document.createElement('strong')
        title.textContent = tm ? theoremLabel(id) : (state.proofLabels === 'lean' ? id.split('.').at(-1) : nodeEntry[1])
        a.append(head, title)
        return a
      },
    })
  }

  // =====================================================================
  // Inspector (Modules + Theorems with Rich Markdown & Reference Box)
  // =====================================================================
  function renderInspector(key) {
    const entry = graphData.nodes[key]
    if (!entry) { hideInspector(); return }
    const [kind, title, summary, docHref, srcHref, deps, usedBy] = entry
    const isModule = kind === 'Module'
    const modMeta = isModule ? arch?.meta?.[key] : null
    const thmMeta = !isModule ? proofsData?.meta?.[key] : null
    const section = document.createElement('section')

    const header = document.createElement('div')
    header.className = 'inspector-head'
    const ey = document.createElement('div')
    ey.className = 'eyebrow'
    if (modMeta) {
      const roleLabel = modMeta.role === 'umbrella' ? 'Umbrella barrel'
        : modMeta.role === 'example' ? 'Worked example'
        : modMeta.role === 'paper' ? 'Formalized paper'
        : `${archPillarById.get(modMeta.pillar)?.title ?? modMeta.pillar}${modMeta.subgroup ? ' · ' + modMeta.subgroup : ''} · Module`
      ey.textContent = roleLabel
      ey.style.setProperty('--pillar-accent', arch.accents[modMeta.pillar] ?? '')
    } else if (thmMeta) {
      const section = sectionById.get(thmMeta.section)
      ey.textContent = section ? numbered(section) : formatProofMod(thmMeta)
      ey.style.setProperty('--pillar-accent', arch.accents[thmMeta.pillar] ?? '')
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
    h2.textContent = modMeta?.shortLabel || thmMeta?.title || title
    section.append(header, h2)

    const codeName = document.createElement('div')
    codeName.className = 'inspector-qualname'
    codeName.textContent = modMeta ? modMeta.name : key
    section.append(codeName)

    const pills = document.createElement('div')
    pills.className = 'inspector-pills'
    if (modMeta) {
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
    } else if (thmMeta) {
      if (thmMeta.headline) {
        const s = document.createElement('span')
        s.className = 'pill-headline'
        s.textContent = '★ Headline result'
        pills.append(s)
      }
      if (thmMeta.axiomsOk) {
        const s = document.createElement('span')
        s.className = 'pill-good'
        s.textContent = '✓ Standard axioms'
        pills.append(s)
      }
    }
    if (pills.childElementCount) section.append(pills)

    const p = document.createElement('p')
    appendRichText(p, summary)
    section.append(p)

    if (thmMeta?.reference) {
      const refBox = document.createElement('div')
      refBox.className = 'inspector-ref'
      const lbl = document.createElement('strong')
      lbl.textContent = 'Reference '
      refBox.append(lbl)
      appendRichText(refBox, thmMeta.reference)
      section.append(refBox)
    }

    const actions = document.createElement('div')
    actions.className = 'inspector-actions'
    actions.append(
      makeLink(docHref, isModule ? 'Open module in docs' : 'Read in API docs', 'north', 'link', true),
      makeLink(srcHref, 'GitHub source', 'north', 'link', true),
    )
    const statement = proofsData.statements[key]
    if (statement) actions.append(makeLink(`${blueprintGraph}#statement=${encodeURIComponent(statement)}`, 'See in the blueprint', 'arrow', 'link', false))
    const proofsSection = isModule && sectionById.get(proofsData.moduleSections[key])
    if (proofsSection) {
      const jump = makeLink(sectionHash(proofsSection), `Open proofs in ${numbered(proofsSection)}`, 'arrow', 'link', false)
      jump.addEventListener('click', () => { state.proofModule = key })
      actions.append(jump)
    }
    if (!isModule && state.proofConeId !== key) {
      const isolate = document.createElement('button')
      isolate.type = 'button'
      isolate.className = 'link isolate-btn'
      isolate.append('Isolate full proof chain ', makeIcon('arrow', 15))
      isolate.addEventListener('click', () => {
        renderProofCone(key)
        renderInspector(key)
        if (zoomTools) zoomTools.hidden = small.matches
      })
      actions.append(isolate)
    }
    section.append(actions)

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
        const tm = proofsData.meta[depId]
        let label = dm?.shortLabel || tm?.title || dep[1]
        if (dm && modMeta && dm.role === 'theory') {
          if (dm.pillar !== modMeta.pillar) {
            const scope = dm.subgroup ? `${dm.pillar} · ${dm.subgroup}` : dm.pillar
            label = `${label} (${scope})`
          } else if (dm.subgroup && dm.subgroup !== modMeta.subgroup) {
            label = `${dm.subgroup} · ${label}`
          }
        } else if (tm && thmMeta && tm.section !== thmMeta.section && sectionById.get(tm.section)?.num) {
          label += ` (${sectionById.get(tm.section).num})`
        }
        list.append(makeLink('#' + encodeURIComponent(depId), label, 'arrow', ''))
      }
      section.append(list)
    }

    if (modMeta) {
      appendList(modMeta.role === 'umbrella' ? 'Re-exports' : 'Imports', deps)
      appendList('Imported by (theory)', usedBy.filter(id => arch.meta[id]?.role === 'theory'))
      appendList('Used in worked examples', usedBy.filter(id => arch.meta[id]?.role === 'example'))
      appendList('Used in papers', usedBy.filter(id => arch.meta[id]?.role === 'paper'))
    } else {
      appendList('Depends on', deps)
      appendList('Used by', usedBy)
    }

    inspector.replaceChildren(section)
    inspector.hidden = false
    if (small.matches) inspector.scrollIntoView({ behavior: 'smooth', block: 'nearest' })
  }

  // =====================================================================
  // Hash Router
  // =====================================================================
  function selectRoute() {
    let id = decodeHash(location.hash.slice(1))
    if (!id) id = 'modules'

    const isModulesSub = id.startsWith('modules/') && archPillarById.has(id.slice(8))
    // An older link to the proofs of a pillar opens its main chapter.
    if (graphData.pillars[id]) {
      id = graphData.pillars[id]
      history.replaceState(null, '', '#' + id)
    }
    const params = new URLSearchParams(id.includes('=') ? id : '')
    const section = sectionById.get(params.get('section'))
    const chapter = section?.chapter ?? chapterById.get(params.get('chapter'))
    const isNode = Boolean(graphData.nodes[id])
    const isModuleNode = isNode && graphData.nodes[id][0] === 'Module'

    const inModules = id === 'modules' || isModulesSub || isModuleNode || (!chapter && id !== 'proofs' && id !== 'atlas' && !isNode)

    // Each mode redraws its graph when it comes back, since zoom and selection follow the last graph drawn.
    const switched = state.mode !== (inModules ? 'modules' : 'proofs')
    state.mode = inModules ? 'modules' : 'proofs'
    modulesView.hidden = !inModules
    proofsView.hidden = inModules
    mapEl.classList.toggle('arch-mode', inModules)
    mapEl.classList.toggle('proofs-mode', !inModules)
    area.classList.toggle('has-arch-bar', true)

    for (const a of links) a.classList.toggle('active', a.hash === (inModules ? '#modules' : '#proofs'))
    if (focus) focus.value = (!isNode || isModuleNode) ? 'modules' : id

    state.selectedEdge = null

    if (inModules) {
      state.proofConeId = null
      if (isModulesSub) {
        state.modPillar = id.slice(8)
        state.selectedId = null
        renderPillarModuleDag(state.modPillar, null)
        mapEl.scrollTop = 0
        hideInspector()
      } else if (isModuleNode) {
        const m = arch?.meta?.[id]
        state.selectedId = id
        if (m && m.role === 'theory' && archPillarById.has(m.pillar)) {
          const same = !switched && state.modPillar === m.pillar && modulesView.querySelector('.pillar-dag-canvas')
          state.modPillar = m.pillar
          if (same && state.applySelection) state.applySelection(id)
          else { renderPillarModuleDag(m.pillar, id); mapEl.scrollTop = 0 }
        } else {
          if (switched || state.modPillar !== null || !modulesView.querySelector('.arch-canvas')) {
            state.modPillar = null
            renderArchOverview()
          }
        }
        renderInspector(id)
      } else {
        state.modPillar = null
        state.selectedId = null
        renderArchOverview()
        mapEl.scrollTop = 0
        hideInspector()
      }
      if (zoomTools) zoomTools.hidden = small.matches
      return
    }

    // Proofs Workbench mode
    state.proofAtlas = id === 'atlas'
    if (id === 'proofs' || id === 'atlas') {
      state.proofChapter = null
      state.proofSection = null
      state.proofModule = 'ALL'
      state.proofConeId = null
      state.proofSearch = ''
      state.selectedId = null
      if (state.proofAtlas) renderProofsAtlas()
      else renderOverview()
      if (proofsMainEl) proofsMainEl.scrollTop = 0
      hideInspector()
      if (zoomTools) zoomTools.hidden = small.matches || state.proofAtlas
    } else if (chapter) {
      if (!section?.modules.some(m => m.id === state.proofModule)) state.proofModule = 'ALL'
      state.proofChapter = chapter.id
      state.proofSection = section?.id ?? null
      state.proofConeId = null
      state.proofSearch = ''
      state.selectedId = null
      if (section) renderSection(section.id)
      else renderChapter(chapter.id)
      hideInspector()
      if (zoomTools) zoomTools.hidden = small.matches
    } else if (isNode) {
      state.selectedId = id
      const inCurrentDag = !state.proofConeId && state.proofSection && proofsView.querySelector(`.thm-pill-card[href="#${CSS.escape(encodeURIComponent(id))}"]`)
      const sameCone = state.proofConeId === id && proofsView.querySelector('.pillar-dag-canvas')
      if (switched && inCurrentDag) {
        renderSection(state.proofSection, id)
      } else if (!switched && (inCurrentDag || sameCone) && state.applySelection) {
        state.applySelection(id)
        renderProofsSidebar()
      } else {
        renderProofCone(id)
        if (proofsMainEl) proofsMainEl.scrollTop = 0
      }
      renderInspector(id)
      if (zoomTools) zoomTools.hidden = small.matches
    }
  }

  if (focus) focus.addEventListener('change', () => { location.hash = encodeURIComponent(focus.value) })
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && !inspector.hidden) dismissInspector()
  })
  window.addEventListener('hashchange', selectRoute)
  small.addEventListener('change', selectRoute)

  let resizeRaf = 0
  let lastMapW = 0
  let lastMapH = 0
  new ResizeObserver(() => {
    cancelAnimationFrame(resizeRaf)
    resizeRaf = requestAnimationFrame(() => {
      const w = mapEl.offsetWidth
      const h = mapEl.offsetHeight
      if (w === lastMapW && h === lastMapH) return
      lastMapW = w
      lastMapH = h
      if (state.drawFn) state.drawFn()
    })
  }).observe(mapEl)

  selectRoute()
}
