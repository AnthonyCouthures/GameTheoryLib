import { readFileSync } from 'node:fs'

/** Inline copy of an SVG in assets/, colored by the page so that it can follow the theme. */
const inline = (file, attributes) => readFileSync(new URL(`../assets/${file}`, import.meta.url), 'utf8').trim()
  .replace(/\s*<style>.*?<\/style>/s, '').replace(/#4a237a|#b01e6e/g, 'currentColor')
  .replace('<svg ', `<svg class="mark" aria-hidden="true" ${attributes} `).replace(/\n\s*/g, '')

/** The library name, with its first word drawn as G∀M∃. */
export const brand = href => `<a class="brand" href="${href}" aria-label="GameTheoryLib">${
  inline('logo.svg', 'width="53" height="16"')}<span>TheoryLib</span></a>`

/** The square G∀M∃ mark, which is also the browser tab icon. */
export const mark = size => inline('mark.svg', `width="${size}" height="${size}"`)
