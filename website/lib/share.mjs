import { esc, icon, link, repo } from './html.mjs'
import external from './papers/external.mjs'

/** Closing box of `papers.html` and `formalize.html`: authors keep their code and we link to it. */
export function shareBox() {
  return `<section class="paper-invite" id="share"><h2>List your paper</h2>
    <p>Keep the Lean code in your own repository, with your co-authors, license and releases. Send us its link and we add the paper to the <a href="papers.html">papers page</a>. The form asks for the paper, the repository, the commit and the main theorem. You do not need to open a pull request.</p>
    <p><a class="button primary" href="${repo}/issues/new?template=list-paper.yml" target="_blank" rel="noopener">List your paper ${icon('north', 14)}</a></p>
    <p>Did you prove a general lemma, a short example or a classic result on the way? ${link(`${repo}/blob/main/CONTRIBUTING.md#contribute-results-from-a-paper`, 'Contribute it to the library')}</p>
  </section>`
}

/** Papers maintained elsewhere, kept apart from the audited ones. Empty until the first entry. */
export function externalPapers(entries = external) {
  if (!entries.length) return ''
  const rows = entries.map(e => {
    const https = url => typeof url === 'string' && url.startsWith('https://')
    if (!e.title || !e.authors?.length || !Number.isInteger(e.year) || !e.result ||
        !https(e.paper) || !https(e.repo) || !/^[0-9a-f]{40}$/.test(e.commit)) {
      throw new Error('Check the fields of the external paper ' + (e.title ?? JSON.stringify(e)))
    }
    return `<li><h3>${esc(e.title)} (${e.year})</h3>
      <p class="paper-authors">${esc(e.authors.join(' · '))}</p>
      <p>${esc(e.result)}</p>
      <div class="paper-links">${link(esc(e.paper), 'Paper')}${link(esc(`${e.repo.replace(/\/$/, '')}/tree/${e.commit}`), `Lean code at ${e.commit.slice(0, 7)}`)}</div></li>`
  })
  return `<section class="paper paper-external" id="external"><h2>Papers using GameTheoryLib</h2>
    <p>The authors maintain and check these formalizations in their own repositories. They are not part of our build or axiom audit.</p>
    <ul>${rows.join('')}</ul></section>`
}
