// Loaded before the stylesheet, so that the theme applies to the first paint.
// doc-gen4 uses the same storage key, so one choice covers the site and /docs/.
{
  const root = document.documentElement
  const device = matchMedia('(prefers-color-scheme: dark)')
  let choice = null // Until the visitor picks a theme, follow the device.

  function apply() {
    const theme = choice ?? (device.matches ? 'dark' : 'light')
    root.dataset.theme = theme
    const button = document.querySelector('#theme')
    if (!button) return
    button.title = `Switch to ${theme === 'dark' ? 'light' : 'dark'} mode`
    button.setAttribute('aria-label', button.title)
  }
  function load() {
    try {
      const saved = localStorage.getItem('theme')
      choice = ['light', 'dark'].includes(saved) ? saved : null
    } catch {} // Storage can be blocked. Then the choice lasts for this page only.
    apply()
  }

  load()
  document.addEventListener('DOMContentLoaded', () => {
    apply()
    document.querySelector('#theme')?.addEventListener('click', () => {
      choice = root.dataset.theme === 'dark' ? 'light' : 'dark'
      try { localStorage.setItem('theme', choice) } catch {}
      apply()
    })
  })
  device.addEventListener('change', apply)
  // Follow a change made in another tab, or before returning with the Back button.
  addEventListener('storage', load)
  addEventListener('pageshow', event => { if (event.persisted) load() })
}
