{
  const steps = [...document.querySelectorAll('details.guide-step')]
  const navLinks = [...document.querySelectorAll('.paper-index a[href^="#"]')]
  const reducedMotion = matchMedia('(prefers-reduced-motion: reduce)')

  function syncNav(activeId) {
    for (const link of navLinks) {
      link.classList.toggle('active', link.getAttribute('href') === '#' + activeId)
    }
  }

  function openTarget(id, { smooth = true, updateHash = false } = {}) {
    const target = document.getElementById(id)
    if (!target) return
    const step = target.closest('details.guide-step')
    if (step) {
      for (const other of steps) {
        if (other !== step) other.open = false
      }
      step.open = true
      const nested = target.closest('details.guide-sub')
      if (nested) nested.open = true
      syncNav(step.id)
    } else {
      syncNav(id)
    }
    if (updateHash && location.hash !== '#' + id) {
      history.replaceState(null, '', '#' + id)
    }
    target.scrollIntoView({ behavior: smooth && !reducedMotion.matches ? 'smooth' : 'auto', block: 'start' })
  }

  for (const step of steps) {
    step.addEventListener('toggle', () => {
      if (!step.open) return
      for (const other of steps) {
        if (other !== step) other.open = false
      }
      syncNav(step.id)
    })
  }

  for (const btn of document.querySelectorAll('[data-step-target]')) {
    btn.addEventListener('click', event => {
      event.preventDefault()
      openTarget(btn.dataset.stepTarget, { updateHash: true })
    })
  }

  for (const link of navLinks) {
    link.addEventListener('click', event => {
      event.preventDefault()
      openTarget(link.getAttribute('href').slice(1), { updateHash: true })
    })
  }

  window.addEventListener('hashchange', () => {
    const id = location.hash.slice(1)
    if (id) openTarget(id)
  })

  const initial = location.hash.slice(1)
  if (initial && document.getElementById(initial)) {
    // The browser cannot scroll to a target inside a closed step, so scroll once it is open.
    openTarget(initial, { smooth: false })
  } else {
    syncNav('paper-scope')
  }

  if ('IntersectionObserver' in window) {
    const partSections = ['paper-scope', 'agents', 'report-outputs', 'share']
      .map(id => document.getElementById(id))
      .filter(Boolean)
    const obs = new IntersectionObserver(entries => {
      const visible = entries
        .filter(e => e.isIntersecting)
        .sort((a, b) => a.boundingClientRect.top - b.boundingClientRect.top)
      if (visible.length) syncNav(visible[0].target.id)
    }, { rootMargin: '-12% 0px -65% 0px', threshold: 0.05 })
    for (const sec of partSections) obs.observe(sec)
  }
}
