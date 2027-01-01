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
