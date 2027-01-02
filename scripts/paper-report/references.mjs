import { fullName, projectMeta } from '../../website/lib/meta.mjs'
import { getFindings } from './render-readme.mjs'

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
    const byId = e.resultId ? results.findIndex(r => r.id === e.resultId) : -1
    return byId >= 0 || !e.leanDecl ? byId : results.findIndex(r => r.leanDecl === e.leanDecl)
  })
  const findingsOf = results.map((_, r) => resultOf.flatMap((found, f) => (found === r ? [f] : [])))
  return { resultOf, findingsOf }
}

/** Generate clean BibTeX entries for the paper, formalization repository, and GameTheoryLib. */
export function renderBibtex(manifest) {
  const paper = manifest.paper ?? {}
  const entries = []
  const firstAuthor = (paper.authors?.[0] || 'paper').split(/\s+/).at(-1).toLowerCase().replace(/[^a-z0-9]/g, '') || 'paper'
  const paperYear = paper.year || ''

  if (paper.title) {
    const isConf = Boolean(paper.booktitle && !paper.journal)
    const lines = [
      `@${isConf ? 'inproceedings' : 'article'}{${firstAuthor}${paperYear},`,
      paper.authors?.length && `  author  = {${paper.authors.join(' and ')}},`,
      `  title   = {{${paper.title}}},`,
      paper.journal && `  journal = {${paper.journal}},`,
      paper.booktitle && `  booktitle = {${paper.booktitle}},`,
      paper.volume && `  volume  = {${paper.volume}},`,
      paper.number && `  number  = {${paper.number}},`,
      (paper.pages || paper.articleNumber) && `  pages   = {${paper.pages || paper.articleNumber}},`,
      paperYear && `  year    = {${paperYear}},`,
      paper.doi && `  doi     = {${paper.doi}},`,
      paper.url && `  url     = {${paper.url}},`,
      '}',
    ].filter(Boolean)
    entries.push(lines.join('\n'))
  }

  if (manifest.repo && !sameRepo(manifest.repo, projectMeta.repo)) {
    const formalYear = manifest.provenance?.auditDate?.slice(0, 4) || paperYear || new Date().getFullYear()
    const lines = [
      `@software{${firstAuthor}${paperYear}lean,`,
      manifest.formalizer && `  author  = {${manifest.formalizer}},`,
      `  title   = {{Lean 4 formalization of "${paper.title ?? manifest.title ?? 'the paper'}"}},`,
      `  year    = {${formalYear}},`,
      `  url     = {${manifest.repo}},`,
      manifest.provenance?.license && `  license = {${manifest.provenance.license}},`,
      '}',
    ].filter(Boolean)
    entries.push(lines.join('\n'))
  }

  const gtlLines = [
    `@software{gametheorylib${projectMeta.year || ''},`,
    `  author  = {${projectMeta.authors.map(fullName).join(' and ')}},`,
    `  title   = {{${projectMeta.title}}},`,
    projectMeta.version && `  version = {${projectMeta.version}},`,
    projectMeta.year && `  year    = {${projectMeta.year}},`,
    `  url     = {${projectMeta.pagesUrl || projectMeta.repo}},`,
    projectMeta.links?.doi && `  doi     = {${projectMeta.links.doi}},`,
    '}',
  ].filter(Boolean)
  entries.push(gtlLines.join('\n'))

  return entries.join('\n\n')
}
