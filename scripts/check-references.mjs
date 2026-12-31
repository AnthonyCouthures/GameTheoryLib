const referenceRoles = new Set([
  'Primary spine (textbook)', 'Specialist textbook', 'Background textbook', 'Survey chapter',
  'Source paper', 'Supporting paper', 'Source preprint', 'Preprint companion',
  'Source thesis', 'Historical', 'Example source', 'Related Lean work',
])

// Keep short register keys and BibTeX keys independent. Ignore TeX grouping,
// spacing, punctuation and case when comparing the titles in the two sources.
function titleKey(title) {
  return title.toLowerCase().replaceAll('∞', 'infty').replace(/[^\p{L}\d]/gu, '')
}

export function collectReferences(text, file, citations) {
  // Only italic titles in a Reference paragraph count, including secondary
  // citations. Inline Lean can contain multiplication signs.
  for (const match of text.matchAll(/^[ \t]*(?:\/--\s*)?Reference:\s+([\s\S]*?)(?=-\/|\n\s*\n)/gm)) {
    const paragraph = match[1].replace(/`[^`]*`/g, '')
    for (const [, title] of paragraph.matchAll(/\*([^*]+)\*/g)) {
      const key = titleKey(title)
      if (!citations.has(key)) {
        const line = text.slice(0, match.index).split('\n').length
        citations.set(key, { location: `${file}:${line}`, title: title.replace(/\s+/g, ' ') })
      }
    }
  }
}

// The first parenthesized publication year after the title belongs to the source.
// A later note can give a different date for the version used for numbering.
function publicationYear(source) {
  const afterTitle = source.split('*').slice(2).join('*')
  return afterTitle.match(/\([^()]*?\b(\d{4})(?:[–-](?:\d{4}|\d{2}))?(?=[,)])/)?.[1]
}

export function checkBibliography(errors, citations, registerText, bib) {
  const cmpKey = (a, b) => {
    const la = a.toLowerCase()
    const lb = b.toLowerCase()
    return la < lb ? -1 : la > lb ? 1 : a < b ? -1 : a > b ? 1 : 0
  }

  const entries = [...bib.matchAll(/^@\w+\{([^,\s]+)\s*,/gm)]
  const bibKeys = entries.map(m => m[1])
  for (let i = 1; i < bibKeys.length; i++) {
    const order = cmpKey(bibKeys[i - 1], bibKeys[i])
    if (order === 0) errors.push(`blueprint/src/references.bib: duplicate citation key \`${bibKeys[i]}\``)
    else if (order > 0) errors.push(`blueprint/src/references.bib: keep citation keys sorted alphabetically (\`${bibKeys[i - 1]}\` before \`${bibKeys[i]}\`)`)
  }

  const register = new Map()
  const refLines = registerText.split('\n')
  for (let i = 0; i < refLines.length; i++) {
    if (refLines[i].startsWith('| Key |') && refLines[i + 1]?.startsWith('|---')) {
      let prev = null
      for (i += 2; i < refLines.length && refLines[i].startsWith('|'); i++) {
        const [, label, role, rawSource] = refLines[i].split('|').map(cell => cell.trim())
        const key = label.match(/^`\[([^\]]+)\]`$/)?.[1]
        // A link may contain dates unrelated to the publication year.
        const source = rawSource?.replace(/\[([^\]]+)\]\(\S+?\)(?=[*"\s.,]|$)/g, '$1')
        const title = source?.split('*')[1]
        const loc = `REFERENCES.md:${i + 1}`
        if (!key || !title) {
          errors.push(`${loc}: expected a citation key, role and italicized source title`)
          continue
        }
        if (!referenceRoles.has(role)) errors.push(`${loc}: unknown source role "${role}" (see Choosing a role)`)
        if (register.has(key)) errors.push(`${loc}: duplicate citation key [${key}]`)
        const year = publicationYear(source)
        if (!year) errors.push(`${loc}: include the publication year in parentheses after the title`)
        register.set(key, { title: titleKey(title), year })
        if (prev !== null && cmpKey(prev, key) > 0) {
          errors.push(`${loc}: keep table sorted alphabetically ([${prev}] before [${key}])`)
        }
        prev = key
      }
    }
  }

  // Match the full title and year before allowing Lean to omit a subtitle or volume.
  const registeredTitles = new Set()
  const rows = [...register.values()]
  for (const [i, entry] of entries.entries()) {
    const key = entry[1]
    const fields = bib.slice(entry.index, entries[i + 1]?.index)
    const title = fields.match(/^\s*title\s*=\s*\{(.+)\}/m)?.[1] ?? ''
    const year = fields.match(/^\s*year\s*=\s*\{(\d{4})\}/m)?.[1]
    const full = titleKey(title)
    // Different authors and different editions can share a title. Keep a dated
    // BibTeX key tied to its own year even when another row matches the edit.
    const keyYear = key.match(/\d{4}/)?.[0]
    if (year && keyYear && year !== keyYear) {
      errors.push(`blueprint/src/references.bib: ${key} has year ${year}, expected ${keyYear}`)
    }
    if (!year || !rows.some(r => r.title === full && r.year === year)) {
      errors.push(`blueprint/src/references.bib: match the title and year of ${key} in REFERENCES.md`)
      continue
    }
    registeredTitles.add(full)
    const short = titleKey(title.split(/: |, Vol\./)[0])
    if (!rows.some(r => r.title === short)) registeredTitles.add(short)
  }
  for (const [key, { location, title }] of citations) {
    if (!registeredTitles.has(key)) {
      errors.push(`${location}: register "${title}" in REFERENCES.md and blueprint/src/references.bib`)
    }
  }
  return bibKeys
}
