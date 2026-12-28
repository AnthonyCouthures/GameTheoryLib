{
  const form = document.querySelector('#audit-filter')
  const rows = [...document.querySelectorAll('#audit-table tbody tr')]
    .map(row => ({ row, text: (row.querySelector('a').textContent + ' ' + row.querySelector('a').hash).toLowerCase() }))
  const output = form.querySelector('output')
  function filter() {
    const words = form.q.value.toLowerCase().split(/\s+/).filter(Boolean)
    let shown = 0
    for (const { row, text } of rows) {
      const show = (form.all.checked || 'h' in row.dataset) &&
        (!form.pillar.value || row.dataset.p === form.pillar.value) && words.every(word => text.includes(word))
      row.hidden = !show
      if (show) shown++
    }
    output.textContent = `${shown} of ${rows.length} theorems`
  }
  form.addEventListener('input', filter)
  form.addEventListener('submit', event => event.preventDefault())
  // The browser can restore the fields after going back.
  addEventListener('pageshow', filter)
}
