import { fullName, projectMeta } from '../../website/lib/meta.mjs'
import { getFindings } from './render-readme.mjs'
import { resolveResultId } from './validate.mjs'

const sameRepo = (a, b) => {
  const clean = url => String(url ?? '').toLowerCase().replace(/(\.git)?\/*$/, '')
  return clean(a) === clean(b)
}

/**
 * Numbered references for the end of a report: GameTheoryLib, the paper, and the repository of the
 * formalization when it is not GameTheoryLib itself. `key` is the citation key and `n` the number.
 */
export function getReferences(manifest) {
  const paper = manifest.paper ?? {}
  const isCommit = rev => /^[0-9a-f]{7,40}$/i.test(rev ?? '')
  const refs = [{
    key: 'gametheorylib',
    authors: projectMeta.authors.map(fullName),
    title: projectMeta.title,
    details: [
      `Version ${projectMeta.version}`,
      isCommit(manifest.gtlRev) && `commit ${manifest.gtlRev.slice(0, 8)}`,
      projectMeta.year,
    ].filter(Boolean).join(', '),
    doi: projectMeta.links.doi,
    url: projectMeta.repo,
  }]
  if (paper.title) {
    const volume = paper.volume ? `${paper.volume}${paper.number ? `(${paper.number})` : ''}` : ''
    refs.push({
      key: 'paper',
      authors: paper.authors ?? [],
      title: paper.title,
      venue: paper.journal || paper.booktitle || '',
      details: [volume, paper.pages || paper.articleNumber, paper.year].filter(Boolean).join(', '),
      doi: paper.doi,
      url: paper.url,
    })
  }
  if (manifest.repo && !sameRepo(manifest.repo, projectMeta.repo)) {
    refs.push({
      key: 'formalization',
      authors: manifest.formalizer ? [manifest.formalizer] : [],
      title: `Lean 4 formalization of “${paper.title ?? manifest.title ?? 'the paper'}”`,
      details: isCommit(manifest.commit) ? `Commit ${manifest.commit.slice(0, 8)}` : '',
      url: manifest.repo,
    })
  }
  return refs.map((ref, i) => ({ ...ref, n: i + 1 }))
}

/** Pair each finding with the result it discusses, using `resultId` and then the Lean name. */
export function linkFindings(manifest) {
  const results = manifest.results ?? []
  const resultOf = getFindings(manifest).map(e => {
    const byId = e.resultId ? results.findIndex(r => resolveResultId(r) === e.resultId) : -1
    return byId >= 0 || !e.leanDecl ? byId : results.findIndex(r => r.leanDecl === e.leanDecl)
  })
  const findingsOf = results.map((_, r) => resultOf.flatMap((found, f) => (found === r ? [f] : [])))
  return { resultOf, findingsOf }
}

const BIB_ESC = {
  '\\': '\\textbackslash{}',
  '{': '\\{',
  '}': '\\}',
  '%': '\\%',
  '&': '\\&',
  '#': '\\#',
  '_': '\\_',
  '$': '\\$',
}

/** Escape plain text for safe inclusion inside BibTeX `{...}` field values (single pass). */
function bibEsc(s) {
  return String(s ?? '').replace(/[\\{}%&#_$]/g, ch => BIB_ESC[ch])
}

/** Keep verbatim `url`/`doi` fields intact while preventing newlines or unbalanced braces. */
function bibVerbatim(s) {
  return String(s ?? '')
    .replace(/[\r\n]+/g, '')
    .replaceAll('{', '%7B')
    .replaceAll('}', '%7D')
}

function bibPages(s) {
  return bibEsc(String(s ?? '').replaceAll('–', '--').replaceAll('—', '--'))
}

function bibAuthorKey(raw) {
  const clean = String(raw ?? '').trim()
  if (!clean) return 'paper'
  const surname = clean.includes(',')
    ? clean.split(',')[0].trim()
    : clean.split(/\s+/).at(-1)
  return surname
    .normalize('NFKD')
    .replace(/[\u0300-\u036f]/g, '')
    .toLowerCase()
    .replace(/[^a-z0-9]/g, '') || 'paper'
}

/** Generate clean BibTeX entries for the paper, formalization repository, and GameTheoryLib. */
export function renderBibtex(manifest) {
  const paper = manifest.paper ?? {}
  const entries = []
  const firstAuthor = bibAuthorKey(paper.authors?.[0])
  const paperYear = String(paper.year ?? '').match(/\b(19|20)\d{2}\b/)?.[0] ?? String(paper.year ?? '').replace(/[^0-9]/g, '')

  if (paper.title) {
    const entryType = paper.booktitle && !paper.journal
      ? 'inproceedings'
      : paper.journal ? 'article' : 'misc'
    const lines = [
      `@${entryType}{${firstAuthor}${paperYear},`,
      paper.authors?.length && `  author  = {${paper.authors.map(bibEsc).join(' and ')}},`,
      `  title   = {{${bibEsc(paper.title)}}},`,
      paper.journal && `  journal = {${bibEsc(paper.journal)}},`,
      paper.booktitle && `  booktitle = {${bibEsc(paper.booktitle)}},`,
      paper.volume && `  volume  = {${bibEsc(paper.volume)}},`,
      paper.number && `  number  = {${bibEsc(paper.number)}},`,
      (paper.pages || paper.articleNumber) && `  pages   = {${bibPages(paper.pages || paper.articleNumber)}},`,
      paperYear && `  year    = {${paperYear}},`,
      paper.doi && `  doi     = {${bibVerbatim(paper.doi)}},`,
      paper.url && `  url     = {${bibVerbatim(paper.url)}},`,
      '}',
    ].filter(Boolean)
    entries.push(lines.join('\n'))
  }

  if (manifest.repo && !sameRepo(manifest.repo, projectMeta.repo)) {
    const formalYear = String(manifest.provenance?.auditDate ?? '').match(/\b(19|20)\d{2}\b/)?.[0]
      || paperYear
      || String(new Date().getFullYear())
    const lines = [
      `@software{${firstAuthor}${paperYear}lean,`,
      manifest.formalizer && `  author  = {${bibEsc(manifest.formalizer)}},`,
      `  title   = {{Lean 4 formalization of \`\`${bibEsc(paper.title ?? manifest.title ?? 'the paper')}''}},`,
      `  year    = {${formalYear}},`,
      `  url     = {${bibVerbatim(manifest.repo)}},`,
      manifest.provenance?.license && `  license = {${bibEsc(manifest.provenance.license)}},`,
      '}',
    ].filter(Boolean)
    entries.push(lines.join('\n'))
  }

  const gtlLines = [
    `@software{gametheorylib${projectMeta.year || ''},`,
    `  author  = {${projectMeta.authors.map(a => bibEsc(fullName(a))).join(' and ')}},`,
    `  title   = {{${bibEsc(projectMeta.title)}}},`,
    projectMeta.version && `  version = {${bibEsc(projectMeta.version)}},`,
    projectMeta.year && `  year    = {${bibEsc(projectMeta.year)}},`,
    `  url     = {${bibVerbatim(projectMeta.pagesUrl || projectMeta.repo)}},`,
    projectMeta.links?.doi && `  doi     = {${bibVerbatim(projectMeta.links.doi)}},`,
    '}',
  ].filter(Boolean)
  entries.push(gtlLines.join('\n'))

  return entries.join('\n\n')
}
