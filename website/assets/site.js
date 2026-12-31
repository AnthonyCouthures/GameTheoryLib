{
  const menu = document.querySelector('#menu')
  const nav = document.querySelector('#nav')
  function openMenu(open) {
    if (!menu || !nav) return
    menu.setAttribute('aria-expanded', open)
    nav.classList.toggle('open', open)
  }
  menu?.addEventListener('click', () => openMenu(!nav.classList.contains('open')))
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
      const code = button.closest('.codebox').querySelector('code')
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
  // Showing thousands of rows freezes phones, and nobody scrolls that far.
  const limit = 60
  let indexPromise = null
  function loadSearchIndex() {
    if (Array.isArray(globalThis.searchIndex)) return Promise.resolve(globalThis.searchIndex)
    if (!indexPromise) {
      indexPromise = new Promise((resolve, reject) => {
        const script = document.createElement('script')
        script.src = finder.dataset.src || 'search-index.js'
        script.onload = () => Array.isArray(globalThis.searchIndex)
          ? resolve(globalThis.searchIndex)
          : reject(new Error('Search index unavailable'))
        script.onerror = () => reject(new Error('Failed to load search index'))
        document.head.append(script)
      }).catch(err => {
        indexPromise = null
        throw err
      })
    }
    return indexPromise
  }
  function search() {
    const entries = globalThis.searchIndex
    if (!Array.isArray(entries)) return
    const term = normalize(input.value)
    const matches = entries.filter(([title, name, kind, , summary]) =>
      match([title, name, kind, summary].join(' '), input.value))
    // Prefer a named result over an incidental match in another description.
    const rank = ([title, name]) => [normalize(title), normalize(name), normalize(name.split('.').at(-1))]
      .reduce((score, key) => Math.min(score, key === term ? 0 : key.startsWith(term) ? 1 : key.includes(term) ? 2 : 3), 3)
    if (term) matches.sort((a, b) => rank(a) - rank(b))
    results.replaceChildren()
    if (!matches.length) results.textContent = 'No results. Try “dominance” or “Nash”.'
    for (const [title, name, kind, url] of matches.slice(0, limit)) {
      const a = document.createElement('a')
      const code = document.createElement('code')
      const tag = document.createElement('small')
      a.href = url
      a.target = '_blank'
      a.rel = 'noopener'
      a.textContent = title
      code.textContent = name
      tag.textContent = kind + ' '
      const arrow = document.createElementNS('http://www.w3.org/2000/svg', 'svg')
      arrow.setAttribute('class', 'ext')
      arrow.setAttribute('aria-hidden', 'true')
      arrow.setAttribute('width', '12')
      arrow.setAttribute('height', '12')
      arrow.setAttribute('viewBox', '0 0 24 24')
      arrow.setAttribute('stroke', 'currentColor')
      arrow.setAttribute('fill', 'none')
      arrow.setAttribute('stroke-width', '1.8')
      arrow.setAttribute('stroke-linecap', 'round')
      arrow.setAttribute('stroke-linejoin', 'round')
      const path = document.createElementNS('http://www.w3.org/2000/svg', 'path')
      path.setAttribute('d', 'M5 19 19 5M6 5h13v13')
      arrow.append(path)
      tag.append(arrow)
      a.append(tag, code)
      results.append(a)
    }
    if (matches.length > limit) {
      const more = document.createElement('p')
      more.className = 'results-more'
      more.textContent = `Showing ${limit} of ${matches.length} results. Type more to narrow them.`
      results.append(more)
    }
  }
  let ignoreSlash = false
  function show(fromSlash = false) {
    openMenu(false)
    ignoreSlash = fromSlash
    input.value = ''
    finder.showModal()
    input.focus()
    results.scrollTop = 0
    if (Array.isArray(globalThis.searchIndex)) {
      search()
      return
    }
    results.textContent = 'Loading search index…'
    loadSearchIndex().then(() => {
      if (finder.open) search()
    }).catch(() => {
      if (finder.open) results.textContent = 'Could not load search index. Close and try again.'
    })
  }
  document.querySelector('#search').addEventListener('click', () => show(false))
  input.addEventListener('input', () => {
    if (ignoreSlash && input.value === '/') {
      input.value = ''
      ignoreSlash = false
    } else if (input.value) {
      ignoreSlash = false
    }
    search()
  })
  finder.addEventListener('keydown', e => {
    if (e.key === 'Escape') {
      e.preventDefault()
      finder.close()
      return
    }
    if (e.key === 'Enter' && e.target === input) results.querySelector('a')?.click()
    if (['ArrowDown', 'ArrowUp'].includes(e.key)) {
      e.preventDefault()
      const list = [input, ...results.querySelectorAll('a')]
      const delta = e.key === 'ArrowDown' ? 1 : -1
      list[(list.indexOf(e.target) + delta + list.length) % list.length].focus()
    }
  })
  document.addEventListener('keyup', e => {
    if (e.key === '/') ignoreSlash = false
  })
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape') openMenu(false)
    if (document.querySelector('dialog[open]') || e.target.isContentEditable || e.target.matches('input,select,textarea')) return
    if (e.key === '/' || ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'k')) {
      e.preventDefault()
      e.stopPropagation()
      const fromSlash = e.key === '/'
      requestAnimationFrame(() => show(fromSlash))
    }
  })
}
