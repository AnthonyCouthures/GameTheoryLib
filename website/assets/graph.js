{
  const area = document.querySelector('.map-area')
  const pillar = document.querySelector('#pillar')
  const focus = document.querySelector('#focus')
  const details = [...area.querySelectorAll('[data-detail]')]
  const views = [...area.querySelectorAll('[data-view]')]
  const localView = views.find(v => v.dataset.view === 'local')
  const links = [...document.querySelectorAll('.map-tools a')]
  const small = matchMedia('(max-width: 800px)')
  const defaultNode = area.dataset.default || 'proofs'
  const decodeHash = h => { try { return decodeURIComponent(h) } catch { return h } }
  const edges = []

  for (const view of views) {
    const nodes = [...view.querySelectorAll('.node')]
    const svg = view.querySelector('svg')
    if (!svg) continue
    for (const node of nodes) {
      const nodeId = decodeHash(node.hash.slice(1))
      const inputs = node.dataset.uses.split(' ').filter(Boolean)
      const incoming = []
      for (const id of inputs) {
        const from = nodes.find(n => decodeHash(n.hash.slice(1)) === id)
        if (!from) continue
        const edge = document.createElementNS(svg.namespaceURI, 'path')
        edge.setAttribute('marker-end', 'url(#' + svg.querySelector('marker').id + ')')
        svg.append(edge)
        const via = [...view.querySelectorAll('[data-via]')].filter(el => el.dataset.via === id + ':' + nodeId)
        incoming.push({ view, from, node, edge, via })
      }
      // Route incoming arrows in the visual order of their last waypoint.
      const last = line => line.via.at(-1) ?? line.from
      incoming.sort((a, b) => last(a).compareDocumentPosition(last(b)) & Node.DOCUMENT_POSITION_FOLLOWING ? -1 : 1)
      incoming.forEach((line, i) => {
        const port = (i - (inputs.length - 1) / 2) * Math.min(28, 100 / inputs.length)
        edges.push({ ...line, port })
      })
    }
  }

  function draw() {
    const center = el => el.offsetLeft + el.offsetWidth / 2
    for (const { view, from, node, edge, via, port } of edges) {
      if (view.hidden) continue
      let x = center(from), y = from.offsetTop + from.offsetHeight
      let path = `M${x} ${y}`
      for (const el of [...via, node]) {
        const tx = center(el) + (el === node ? port : 0)
        const ty = el.offsetTop - 2
        const mid = (y + ty) / 2
        path += ` C${x} ${mid} ${tx} ${mid} ${tx} ${ty}`
        x = tx
        y = el.offsetTop + el.offsetHeight
        if (el !== node) path += ' V' + y
      }
      edge.setAttribute('d', path)
    }
  }

  let activePillar = 'proofs'

  function selectNode() {
    let id = decodeHash(location.hash.slice(1))
    if (id === 'proofs' || id.startsWith('pillar-')) activePillar = id
    if (small.matches && (!id || id === 'proofs' || id.startsWith('pillar-'))) id = defaultNode
    const detail = details.find(s => s.dataset.detail === id) ?? details[0]
    const key = detail.dataset.detail

    const preferredView = views.find(v => v.dataset.view === activePillar)
    let node = preferredView ? [...preferredView.querySelectorAll('.node')].find(n => decodeHash(n.hash.slice(1)) === key) : null
    if (!node) node = [...area.querySelectorAll('.diagram .node')].find(n => decodeHash(n.hash.slice(1)) === key)

    const overview = node?.closest('[data-view]') ?? views.find(v => v.dataset.view === key)
    const isGraphOverview = overview && overview.dataset.view !== 'modules'
    const view = !overview || (small.matches && isGraphOverview) ? localView : overview

    for (const v of views) v.hidden = view !== v
    for (const s of details) s.hidden = s !== detail
    for (const a of links) a.classList.toggle('active', a.hash === (view.dataset.view === 'modules' ? '#modules' : '#proofs'))
    if (pillar) {
      pillar.value = view.dataset.view.startsWith('pillar-') ? view.dataset.view : 'proofs'
      pillar.hidden = view.dataset.view === 'modules'
    }
    focus.value = key.startsWith('module') || key.startsWith('pillar-') ? 'proofs' : key

    // Trace prerequisites within the currently active view.
    const trace = new Set(node ? [node] : [])
    for (const { view: ev, from, node: to, edge } of [...edges].reverse()) {
      const onPath = ev === view && trace.has(to)
      edge.classList.toggle('traced', onPath)
      if (onPath) trace.add(from)
    }
    for (const n of area.querySelectorAll('.node')) {
      n.classList.toggle('selected', n === node)
      n.classList.toggle('traced', trace.has(n))
    }
    for (const { view: ev, edge, from, node: to } of edges) {
      edge.classList.toggle('active', ev === view && (from === node || to === node))
    }

    if (view === localView) {
      // Declarations outside the overview (or on narrow screens) get a one-hop map.
      view.replaceChildren()
      const groups = [...detail.querySelectorAll('h4')].map(h => {
        const group = document.createElement('div')
        group.append(h.cloneNode(true))
        for (let a = h.nextElementSibling; a && a.tagName !== 'H4'; a = a.nextElementSibling) {
          group.append(a.cloneNode(true))
        }
        return group
      })
      const center = document.createElement('strong')
      center.textContent = detail.querySelector('h2').textContent
      view.append(groups[0], center, groups[1])
    }
    draw()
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
  new ResizeObserver(draw).observe(area)
  selectNode()
}
