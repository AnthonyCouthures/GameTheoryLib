import { readFileSync } from 'node:fs'
import { root } from './catalog.mjs'

const src = root + 'blueprint/src/'
const token = /\\(chapter|section)(\*?)\{((?:[^{}]|\{[^{}]*\})*)\}|\\(begin|end|label|lean)\{([^}]*)\}/g

function plainTitle(tex) {
  const title = tex.replace(/~/g, ' ').replace(/``|''/g, '"').replace(/`|'/g, '’').replace(/--/g, '–').replace(/\s+/g, ' ').trim()
  if (/[\\${}]/.test(title)) throw new Error(`The blueprint title "${tex}" needs a rule in website/lib/outline.mjs.`)
  return title
}

/**
 * Reads the chapters and sections of the blueprint from its LaTeX source, and the place of each Lean
 * name in them. The ids (ch_2, ch_2_s_1) are those of the blueprint dependency graph, which also
 * counts the unnumbered chapters and sections.
 */
export function readOutline() {
  const chapters = []
  const places = new Map()
  let chapterCount = 0
  let chapter = null
  let section = null
  for (const [, file] of readFileSync(src + 'content.tex', 'utf8').matchAll(/^\\input\{(.+)\}/gm)) {
    const tex = readFileSync(`${src}${file}.tex`, 'utf8').replace(/(?<!\\)%.*/g, '')
    const open = []
    for (const [, level, star, heading, command, value] of tex.matchAll(token)) {
      if (level === 'chapter') {
        chapterCount++
        section = null
        chapter = star ? null : { id: 'ch_' + chapterCount, num: String(chapters.length + 1), title: plainTitle(heading), sections: [] }
        if (chapter) chapters.push(chapter)
      } else if (level === 'section') {
        if (!chapter) continue
        if (star) throw new Error(`${file}.tex: number the section "${heading}", or update website/lib/outline.mjs.`)
        const n = chapter.sections.length + 1
        section = { id: `${chapter.id}_s_${n}`, num: `${chapter.num}.${n}`, title: plainTitle(heading) }
        chapter.sections.push(section)
      } else if (command === 'begin') open.push({ names: [] })
      else if (command === 'label') { if (open.length) open.at(-1).label ??= value }
      else if (command === 'lean') open.at(-1)?.names.push(...value.split(',').map(name => name.trim()))
      else {
        const { label, names } = open.pop()
        for (const name of names) {
          if (!section || !label) throw new Error(`${file}.tex: ${name} needs a labeled statement inside a section.`)
          if (!places.has(name)) places.set(name, { chapter: chapter.id, section: section.id, label })
        }
      }
    }
  }
  return { chapters, places }
}

/** Fails if the blueprint graph page `html` numbers its chapters or sections in another way. */
export function checkOutline(html, { chapters }) {
  for (const { id, sections } of chapters) {
    for (const name of [id, ...sections.map(s => s.id)]) {
      if (!html.includes(`"${name}"`)) throw new Error(`The blueprint graph has no ${name}. Update website/lib/outline.mjs.`)
    }
  }
}
