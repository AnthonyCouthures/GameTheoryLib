{
  const steps = [...document.querySelectorAll('details.guide-step')]
  const navLinks = [...document.querySelectorAll('.paper-index a[href^="#"]')]

  function syncNav(activeId) {
    for (const link of navLinks) {
      link.classList.toggle('active', link.getAttribute('href') === '#' + activeId)
    }
  }

  function openTarget(id, { scroll = true, updateHash = false } = {}) {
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
    if (scroll) {
      (step && target === step ? step : target).scrollIntoView({ behavior: 'smooth', block: 'start' })
    }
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
      openTarget(btn.dataset.stepTarget, { scroll: true, updateHash: true })
    })
  }

  for (const link of navLinks) {
    link.addEventListener('click', event => {
      event.preventDefault()
      openTarget(link.getAttribute('href').slice(1), { scroll: true, updateHash: true })
    })
  }

  window.addEventListener('hashchange', () => {
    const id = location.hash.slice(1)
    if (id) openTarget(id, { scroll: true })
  })

  const initial = location.hash.slice(1)
  if (initial && document.getElementById(initial)) {
    openTarget(initial, { scroll: false })
  } else {
    syncNav('agents')
  }
}
