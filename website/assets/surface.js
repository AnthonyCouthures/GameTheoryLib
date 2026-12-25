// Orthographic projection of the expected row payoff in the two-row subgame.
// Angles spread out the corners without changing the attainable probabilities.
{
  const host = document.querySelector('.surface')
  const dialog = document.querySelector('#plot')
  const probability = t => (1 - Math.cos(Math.PI * t)) / 2
  const payoff = (x, y) => {
    const p = probability(x), q = probability(y)
    return p * q + (1 - p) * (1 - q)
  }
  const project = (x, y, z = payoff(x, y)) => [56 + 324 * x + 192 * y, 254 + 92 * x - 130 * y - 174 * z]
  const point = (...args) => project(...args).map(n => n.toFixed(2)).join(',')
  const curve = (start, end, fn) => Array.from({ length: 65 }, (_, i) =>
    point(...fn(start + (end - start) * i / 64))).join(' L')
  const across = y => 'M' + curve(0, 1, x => [x, y])
  const up = x => 'M' + curve(0, 1, y => [x, y])
  const n = 40
  let mesh = ''
  // Paint from back to front. Each ribbon follows two parallel sections.
  for (let i = n; i >= 0; i--) {
    const y = i / n
    if (i < n) mesh += `<path d="${across(y)} L${curve(1, 0, x => [x, y + 1/n])}Z" style="fill:var(--plot-fill)" fill-opacity=".78" stroke="none"/>`
    mesh += `<path d="${across(y)}"/>`
  }
  for (let i = 0; i <= n; i++) mesh += `<path d="${up(i / n)}"/>`
  host.innerHTML = `<svg viewBox="0 0 640 390" role="img" aria-label="Wireframe plot of the row player’s expected payoff in the Top and Bottom subgame">
    <g fill="none" style="stroke:var(--plot-axis)" stroke-width="1.1">
      <path d="M56 254 56 24m-4 9 4-9 4 9M56 254 425 359m-8-7 8 7-11 1M380 346 606 193m-11 2 11-2-6 10"/>
      <path d="M56 254 248 124 572 216V42" stroke-dasharray="4 5"/>
    </g>
    <g class="axis"><text x="40" y="18">u₁</text><text x="434" y="370">x</text><text x="613" y="193">y</text></g>
    <g style="stroke:var(--plot-line)" stroke-width=".92" fill="none" stroke-linejoin="round">${mesh}
      <path d="${across(0)}${up(0)}${across(1)}${up(1)}" stroke-width="1.65"/>
    </g><g class="cross"></g></svg>`

  function mark(element, x, y) {
    const [a, b] = project(x, y)
    element.querySelector('.cross').innerHTML = `<g style="stroke:var(--plot-mark)" fill="none">
      <path d="M${point(x, 0, 0)} L${point(x, y, 0)} L${point(1, y, 0)} M${point(x, y, 0)} L${point(x, y)}" stroke-dasharray="4 4"/>
      <path d="${up(x)}${across(y)}" stroke-width="2.1"/>
      <circle cx="${a}" cy="${b}" r="6.8" style="fill:var(--plot-dot);stroke:var(--surface)" stroke-width="2.6"/></g>`
  }
  const inputs = dialog.querySelectorAll('input')
  const preview = dialog.querySelector('.preview')
  const output = dialog.querySelector('output')
  const coordinates = () => [...inputs].map(input => input.valueAsNumber)
  function update() {
    const [x, y] = coordinates()
    mark(preview, x, y)
    output.textContent = `Top  ${probability(x).toFixed(2)}     Left  ${probability(y).toFixed(2)}     u₁  ${payoff(x, y).toFixed(2)}`
  }
  mark(host, ...coordinates())
  dialog.addEventListener('close', () => mark(host, ...coordinates()))
  host.parentElement.addEventListener('click', () => {
    preview.replaceChildren(host.firstChild.cloneNode(true))
    update()
    dialog.showModal()
  })
  for (const input of inputs) input.addEventListener('input', update)
}
