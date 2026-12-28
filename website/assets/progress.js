{
  const form = document.querySelector('#audit-filter')
  const output = form.querySelector('output')
  const pillars = [...document.querySelectorAll('.audit-pillar')].map(box => ({
    box,
    modules: [...box.querySelectorAll('.audit-module')].map(el => ({
      el,
      rows: [...el.querySelectorAll('tbody tr')].map(row => {
        const a = row.querySelector('a')
        return { row, text: [a.textContent, a.hash, el.dataset.m].join(' ').toLowerCase() }
      }),
    })),
  }))
  const total = pillars.reduce((n, p) => n + p.modules.reduce((k, m) => k + m.rows.length, 0), 0)
  let searched = false
  function filter() {
    const words = form.q.value.toLowerCase().split(/\s+/).filter(Boolean)
    const headline = form.headline.checked
    const active = words.length > 0 || headline
    let shown = 0
    for (const { box, modules } of pillars) {
      let inPillar = 0
      for (const m of modules) {
        let inModule = 0
        for (const { row, text } of m.rows) {
          row.hidden = (headline && !('h' in row.dataset)) || !words.every(word => text.includes(word))
          if (!row.hidden) inModule++
        }
        // Modules without theorems stay listed until a filter is set.
        m.el.hidden = active && !inModule
        inPillar += inModule
      }
      box.hidden = active && !inPillar
      shown += inPillar
    }
    // Open what a search found, and its theorems too when the list stays short. Close it all afterwards.
    if (words.length || searched) {
      for (const { box, modules } of pillars) {
        box.open = words.length > 0 && !box.hidden
        for (const m of modules) m.el.open = words.length > 0 && !m.el.hidden && shown <= 40
      }
    }
    searched = words.length > 0
    output.textContent = active ? `${shown} of ${total} theorems` : `${total} theorems`
  }
  form.addEventListener('input', filter)
  form.addEventListener('submit', event => event.preventDefault())
  // The browser can restore the fields after going back.
  addEventListener('pageshow', () => { if (form.q.value || form.headline.checked) filter() })
}
