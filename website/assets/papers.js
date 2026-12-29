// Client-side search, category/subject filtering, and deep-link expansion for papers.html.
{
  const input = document.getElementById('paper-filter')
  const tabs = [...document.querySelectorAll('.papers-filter-tabs .filter-tab')]
  const topicChips = [...document.querySelectorAll('.papers-topic-bar .topic-chip')]
  const cardTagBtns = [...document.querySelectorAll('[data-topic-pick]')]
  const cards = [...document.querySelectorAll('[data-paper-kind]')]
  const sections = [...document.querySelectorAll('[data-paper-section]')]
  const countEl = document.getElementById('paper-count')
  const emptyEl = document.getElementById('papers-empty')
  const resetBtn = document.getElementById('papers-reset')
  let activeKind = 'all'
  let activeTopic = 'all'

  function syncButtons() {
    for (const t of tabs) {
      const on = (t.dataset.filter || 'all') === activeKind
      t.classList.toggle('is-active', on)
      t.setAttribute('aria-pressed', on ? 'true' : 'false')
    }
    for (const c of topicChips) {
      const on = (c.dataset.topic || 'all') === activeTopic
      c.classList.toggle('is-active', on)
      c.setAttribute('aria-pressed', on ? 'true' : 'false')
    }
    for (const b of cardTagBtns) {
      b.classList.toggle('is-active', activeTopic !== 'all' && b.dataset.topicPick === activeTopic)
    }
  }

  function applyFilter() {
    const q = (input?.value ?? '').trim().toLowerCase()
    let shown = 0
    for (const card of cards) {
      const kindOk = activeKind === 'all' || card.dataset.paperKind === activeKind
      const tags = (card.dataset.paperTags ?? '').split('|').filter(Boolean)
      const topicOk = activeTopic === 'all' || tags.includes(activeTopic)
      const textOk = !q || (card.dataset.paperSearch ?? '').includes(q)
      const visible = kindOk && topicOk && textOk
      card.hidden = !visible
      if (visible) shown++
    }
    for (const sec of sections) {
      const hasVisible = [...sec.querySelectorAll('[data-paper-kind]')].some(c => !c.hidden)
      sec.hidden = !hasVisible
    }
    if (countEl) {
      countEl.textContent = `Showing ${shown} of ${cards.length} paper${cards.length === 1 ? '' : 's'}`
    }
    if (emptyEl) emptyEl.hidden = shown > 0
  }

  function resetAll() {
    if (input) input.value = ''
    activeKind = 'all'
    activeTopic = 'all'
    syncButtons()
    applyFilter()
  }

  for (const tab of tabs) {
    tab.addEventListener('click', () => {
      activeKind = tab.dataset.filter || 'all'
      syncButtons()
      applyFilter()
    })
  }

  for (const chip of topicChips) {
    chip.addEventListener('click', () => {
      const next = chip.dataset.topic || 'all'
      activeTopic = activeTopic === next && next !== 'all' ? 'all' : next
      syncButtons()
      applyFilter()
    })
  }

  for (const btn of cardTagBtns) {
    btn.addEventListener('click', () => {
      const next = btn.dataset.topicPick || 'all'
      activeTopic = activeTopic === next ? 'all' : next
      syncButtons()
      applyFilter()
    })
  }

  input?.addEventListener('input', applyFilter)
  resetBtn?.addEventListener('click', resetAll)

  // Deep-linking: if a hash points to a hidden section/card or to a theorem/section
  // inside a collapsed core paper map, reset filters, open details, and scroll cleanly.
  function revealHash() {
    if (!location.hash || location.hash.length < 2) return
    let id
    try { id = decodeURIComponent(location.hash.slice(1)) } catch { return }
    const target = document.getElementById(id)
    if (!target) return
    const card = target.closest('[data-paper-kind]')
    let changed = false
    if (target.hidden || card?.hidden || target.closest('[hidden]')) {
      resetAll()
      changed = true
    }
    const details = target.closest('details.paper-map-details')
    if (details && !details.open) {
      details.open = true
      changed = true
    }
    if (changed) {
      requestAnimationFrame(() => target.scrollIntoView({ behavior: 'smooth', block: 'start' }))
    }
  }

  window.addEventListener('hashchange', revealHash)
  revealHash()
}
