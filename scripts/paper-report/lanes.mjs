/**
 * Layout shared by the map and the proof cards of a report. An arrow that passes a row gets a free lane
 * there, so it never runs behind a node. The page inlines these functions, so each must stand alone.
 */

/**
 * Order the nodes of each row, given from top to bottom, to reduce crossings. Every `[from, to]` edge
 * points down. Arrows that leave the same node share their lanes.
 *
 * Returns `rows`, which also hold the lanes, the set of `lanes`, and `route(from, to)`: the nodes and
 * lanes that the arrow visits.
 */
export function orderRows(rows, edges) {
  const rowOf = new Map(rows.flatMap((row, r) => row.map(id => [id, r])))
  const down = edges.filter(([u, v]) => rowOf.get(u) < rowOf.get(v))
  const laneKey = (u, r) => 'lane ' + r + ' ' + u
  const route = (u, v) => {
    const stops = [u]
    for (let r = rowOf.get(u) + 1; r < rowOf.get(v); r++) stops.push(laneKey(u, r))
    return [...stops, v]
  }
  let best = rows.map(row => [...row])
  const lanes = new Set(), above = new Map(), below = new Map()
  const link = (map, a, b) => map.set(a, (map.get(a) ?? new Set()).add(b))
  for (const [u, v] of down) {
    const stops = route(u, v)
    stops.slice(1).forEach((b, i) => {
      if (b !== v && !lanes.has(b)) {
        lanes.add(b)
        best[rowOf.get(u) + 1 + i].push(b)
      }
      link(below, stops[i], b)
      link(above, b, stops[i])
    })
  }
  const places = row => new Map(row.map((id, i) => [id, (i + 0.5) / row.length]))
  const crossings = order => {
    let n = 0
    for (let r = 1; r < order.length; r++) {
      const at = places(order[r - 1])
      const ends = order[r].map(id => [...(above.get(id) ?? [])].map(u => at.get(u)))
      for (let i = 0; i < ends.length; i++) for (let j = i + 1; j < ends.length; j++) {
        for (const a of ends[i]) for (const b of ends[j]) if (a > b) n++
      }
    }
    return n
  }
  const order = best.map(row => [...row])
  let least = Infinity
  for (let sweep = 0; sweep < 12 && least; sweep++) {
    const toEnd = sweep % 2 === 0
    for (let k = 1; k < order.length; k++) {
      const r = toEnd ? k : order.length - 1 - k
      const at = places(order[toEnd ? r - 1 : r + 1]), own = places(order[r])
      const mean = id => {
        const xs = [...((toEnd ? above : below).get(id) ?? [])].map(x => at.get(x))
        return xs.length ? xs.reduce((a, b) => a + b) / xs.length : own.get(id)
      }
      const key = new Map(order[r].map(id => [id, mean(id)]))
      order[r].sort((a, b) => key.get(a) - key.get(b))
    }
    const n = crossings(order)
    if (n < least) {
      least = n
      best = order.map(row => [...row])
    }
  }
  return { rows: best, lanes, route }
}

/** An SVG path through stops `{ x, top, bottom }`: straight down each stop, and across only between them. */
export function lanePath(stops) {
  const n = v => Math.round(v * 10) / 10
  return stops.map(({ x, top, bottom }, i) => {
    if (!i) return `M${n(x)} ${n(top)}V${n(bottom)}`
    const from = stops[i - 1], middle = n((from.bottom + top) / 2)
    return `C${n(from.x)} ${middle} ${n(x)} ${middle} ${n(x)} ${n(top)}V${n(bottom)}`
  }).join('')
}
