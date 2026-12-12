{
  const modes = [...document.querySelectorAll('#modes button')]
  const steps = modes.map((_, k) => [...document.querySelectorAll(`[data-mode="${k}"]`)])
  const next = document.querySelector('#next')
  const previous = document.querySelector('#previous')
  const cells = [...document.querySelectorAll('.board td span')]
  const path = [0, 1, 3, 2, 0]
  let mode = 0, index = 0

  function show(k, i) {
    mode = k
    index = i
    modes.forEach((button, j) => button.setAttribute('aria-pressed', j === k))
    for (const section of steps.flat()) section.hidden = section !== steps[k][i]
    cells.forEach((cell, j) => {
      const excluded = !k && ((i >= 1 && j < 4) || (i === 2 && j === 5))
      const active = k ? j === path[i] : i === 2 && j === 4
      cell.classList.toggle('eliminated', excluded)
      cell.classList.toggle('current', active)
      const direction = k && j === path[i - 1] ? ['→', '↓', '←', '↑'][i - 1] : ''
      cell.dataset.move = direction
      cell.setAttribute('aria-label', cell.textContent + (excluded ? ' eliminated' : active ? ' current' : ''))
    })
    previous.disabled = i === 0
    next.querySelector('span').textContent = i === steps[k].length - 1 ? 'Restart' : k ? 'Next move' : 'Next round'
  }

  modes.forEach((button, k) => button.addEventListener('click', () => show(k, 0)))
  next.addEventListener('click', () => show(mode, (index + 1) % steps[mode].length))
  previous.addEventListener('click', () => show(mode, index - 1))
  show(0, 0)
}
