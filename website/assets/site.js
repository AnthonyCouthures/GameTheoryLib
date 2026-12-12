{
  const menu = document.querySelector('#menu')
  const nav = document.querySelector('#nav')
  function openMenu(open) {
    menu.setAttribute('aria-expanded', open)
    nav.classList.toggle('open', open)
  }
  menu.addEventListener('click', () => openMenu(!nav.classList.contains('open')))
  for (const button of document.querySelectorAll('[data-close]')) {
    button.addEventListener('click', () => button.closest('dialog').close())
  }
  for (const dialog of document.querySelectorAll('dialog')) {
    dialog.addEventListener('click', event => {
      if (event.target !== dialog) return
      const { left, right, top, bottom } = dialog.getBoundingClientRect()
      if (event.clientX < left || event.clientX > right || event.clientY < top || event.clientY > bottom) dialog.close()
    })
  }
  for (const button of document.querySelectorAll('.copy')) {
    button.addEventListener('click', async () => {
      const code = button.closest('.identifier,.codebox').querySelector('code')
      const label = button.querySelector('span')
      try {
        await navigator.clipboard.writeText(code.textContent)
        label.textContent = 'Copied'
      } catch {
        const range = document.createRange()
        range.selectNodeContents(code)
        getSelection().removeAllRanges()
        getSelection().addRange(range)
        label.textContent = 'Selected'
      }
      setTimeout(() => { label.textContent = 'Copy' }, 1700)
    })
  }

  const finder = document.querySelector('#finder')
  const input = finder.querySelector('input')
  const results = finder.querySelector('.results')
  const normalize = value => value.toLowerCase().replace(/[\s._-]/g, '')
  const match = (str, q) => q.trim().split(/\s+/).every(word => normalize(str).includes(normalize(word)))
  function search() {
    const term = normalize(input.value)
    const matches = searchIndex.filter(([title, name, kind, , summary]) =>
      match([title, name, kind, summary].join(' '), input.value))
    // Prefer a named result over an incidental match in another description.
    const rank = ([title, name]) => [normalize(title), normalize(name), normalize(name.split('.').at(-1))]
      .reduce((score, key) => Math.min(score, key === term ? 0 : key.startsWith(term) ? 1 : key.includes(term) ? 2 : 3), 3)
    if (term) matches.sort((a, b) => rank(a) - rank(b))
    results.replaceChildren()
    if (!matches.length) results.textContent = 'No results. Try “dominance” or “Nash”.'
    for (const [title, name, kind, url] of matches) {
      const a = document.createElement('a')
      const code = document.createElement('code')
      const tag = document.createElement('small')
      a.href = url
      a.textContent = title
      code.textContent = name
      tag.textContent = kind
      a.append(tag, code)
      results.append(a)
    }
  }
  function show() {
    openMenu(false)
    input.value = ''
    search()
    finder.showModal()
    input.focus()
    results.scrollTop = 0
  }
  document.querySelector('#search').addEventListener('click', show)
  input.addEventListener('input', search)
  finder.addEventListener('keydown', e => {
    if (e.key === 'Escape') {
      e.preventDefault()
      finder.close()
      return
    }
    if (e.key === 'Enter' && e.target === input) results.firstElementChild?.click()
    if (['ArrowDown', 'ArrowUp'].includes(e.key)) {
      e.preventDefault()
      const list = [input, ...results.children]
      const delta = e.key === 'ArrowDown' ? 1 : -1
      list[(list.indexOf(e.target) + delta + list.length) % list.length].focus()
    }
  })
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape') openMenu(false)
    if (document.querySelector('dialog[open]') || e.target.matches('input,select,textarea')) return
    if (e.key === '/' || ((e.ctrlKey || e.metaKey) && e.key === 'k')) {
      e.preventDefault()
      show()
    }
  })

  const query = document.querySelector('#query')
  if (query) {
    const clear = document.querySelector('#clear')
    const controls = [...document.querySelectorAll('.filters :is(input,select)')]
    const rows = [...document.querySelectorAll('.entries li')]
    function filter() {
      const module = document.querySelector('#modules')?.value
      const kind = document.querySelector('#kinds').value
      let n = 0
      for (const row of rows) {
        row.hidden = (module && row.dataset.module !== module) || (kind && row.dataset.kind !== kind)
          || !match(row.textContent + ' ' + row.dataset.id, query.value)
        if (!row.hidden) n++
      }
      document.querySelector('.found span').textContent = n + (n === 1 ? ' declaration' : ' declarations')
      document.querySelector('#empty').hidden = n !== 0
      clear.hidden = !controls.some(c => c.value)
    }
    for (const c of controls) c.addEventListener('input', filter)
    clear.addEventListener('click', () => {
      for (const c of controls) c.value = ''
      filter()
      query.focus()
    })
    window.addEventListener('pageshow', filter)
  }
}
