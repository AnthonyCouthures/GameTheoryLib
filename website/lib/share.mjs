import { codebox, esc, formatDoc, icon, link, page, repo } from './html.mjs'
import external from './papers/external.mjs'

const badgeSnippet = `[![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/)`
const papersArchiveRepo = 'https://github.com/GameTheoryLib/papers'

/** Closing box of `papers.html` and `formalize.html`: authors keep their code or submit to the community archive. */
export function shareBox() {
  return `<section class="paper-invite" id="share"><h2>List or archive your paper</h2>
    <p><strong>Option 1 — Host in your own repository:</strong> keep the Lean code, license and releases under your own account and send us its link to appear on the <a href="papers.html#external">papers page</a> (reviewed by maintainers — not auto-merged). You do not need to open a pull request.</p>
    <p><strong>Option 2 — Submit to the community archive:</strong> if you prefer not to manage your own repository or GitHub Pages, submit your version-pinned folder (<code>papers/&lt;Key&gt;/</code>) to ${link(papersArchiveRepo, 'GameTheoryLib/papers')}; CI checks zero <code>sorry</code> and standard axioms, and once merged your Audit Report and Blueprint Graph are published automatically.</p>
    <p class="hero-actions"><a class="button primary" href="${repo}/issues/new?template=list-paper.yml" target="_blank" rel="noopener">List your paper ${icon('north', 14)}</a>
    <a class="button" href="${papersArchiveRepo}/blob/main/CONTRIBUTING.md" target="_blank" rel="noopener">Submit to archive ${icon('north', 14)}</a></p>
    <p>Did you prove a general lemma, a short example or a classic result on the way? ${link(`${repo}/blob/main/CONTRIBUTING.md#contribute-results-from-a-paper`, 'Contribute it to the library')}</p>
    <details class="guide-sub"><summary>Add the “Built with GameTheoryLib” badge to your README</summary>
      <p>Tag your repository with the <code>gametheorylib</code> GitHub topic, include an open-source <code>LICENSE</code> (e.g. Apache-2.0 or MIT), and optionally drop this badge in your <code>README.md</code>:</p>
      ${codebox('README badge (Markdown)', badgeSnippet, '', 'plain')}
    </details>
  </section>`
}

/** Papers maintained elsewhere, kept apart from the audited ones. Empty until the first entry. */
export function externalPapers(entries = external, data = null) {
  if (!entries.length) return ''
  const rows = entries.map(e => {
    const https = url => typeof url === 'string' && url.startsWith('https://')
    if (!e.title || !e.authors?.length || !Number.isInteger(e.year) || !e.result ||
        !https(e.paper) || !https(e.repo) || !/^[0-9a-f]{40}$/.test(e.commit)) {
      throw new Error('Check the fields of the external paper ' + (e.title ?? JSON.stringify(e)))
    }
    const base = e.repo.replace(/\/$/, '')
    const blob = p => `${base}/blob/${e.commit}/${p}`
    const c = e.counts ?? {}
    const pills = [
      c.proved ? `<span class="score-pill score-proved"><strong>${c.proved}</strong> proved</span>` : '',
      c.fixed ? `<span class="score-pill score-fixed"><strong>${c.fixed}</strong> fixed</span>` : '',
      c.counterexamples ? `<span class="score-pill score-counter"><strong>${c.counterexamples}</strong> counterexamples</span>` : '',
      c.outOfScope ? `<span class="score-pill score-scope"><strong>${c.outOfScope}</strong> out of scope</span>` : '',
    ].filter(Boolean).join('')

    const usesItems = (e.uses ?? []).map(id => {
      if (!data) return null
      const item = data.byId.get(id)
      if (!item) throw new Error(`Unknown GameTheoryLib declaration ${id} in external paper ${e.key ?? e.title}`)
      return item
    }).filter(Boolean)

    const apiChips = usesItems.map(item =>
      `<a class="api-chip" href="${page(item)}" target="_blank" rel="noopener"><code>${esc(item.name)}</code> ${icon('north', 11)}</a>`
    ).join('')

    const links = [
      link(esc(e.paper), 'Paper'),
      e.preprint && https(e.preprint) ? link(esc(e.preprint), 'Preprint') : '',
      e.reportUrl && https(e.reportUrl) ? link(esc(e.reportUrl), 'Audit report') : '',
      e.graphUrl && https(e.graphUrl) ? link(esc(e.graphUrl), 'Dependency graph') : '',
      link(esc(`${base}/tree/${e.commit}`), `Lean code at ${e.commit.slice(0, 7)}`),
      e.notesPath ? link(esc(blob(e.notesPath)), 'Notes & errata') : '',
      e.auditPath ? link(esc(blob(e.auditPath)), 'Blind LaTeX audit') : '',
      e.checkPath ? link(esc(blob(e.checkPath)), 'Axiom check') : '',
    ].filter(Boolean).join('')

    const metaBadges = [
      e.lean ? `<span class="score-pill score-meta">Lean v${esc(e.lean)}</span>` : '',
      e.loc ? `<span class="score-pill score-meta">~${esc(e.loc.toLocaleString('en-US'))} LOC</span>` : '',
    ].filter(Boolean).join('')

    return `<li class="ext-card"${e.key ? ` id="${esc(e.key)}"` : ''}>
      ${(e.venue || metaBadges) ? `<div class="ext-card-top">
        <span class="paper-source">${e.key ? `${esc(e.key)} · ` : ''}${esc(e.venue ? `${e.venue} (${e.year})` : String(e.year))}</span>
        ${metaBadges ? `<span class="ext-badges">${metaBadges}</span>` : ''}
      </div>` : ''}
      <h3>${esc(e.title)} (${e.year})</h3>
      <p class="paper-authors">${esc(e.authors.join(' · '))}${e.formalizer ? ` · Formalized by <strong>@${esc(e.formalizer)}</strong>` : ''}</p>
      <p>${esc(e.result)}</p>
      ${pills ? `<div class="scorecard" aria-label="Formalization scorecard">${pills}</div>` : ''}
      ${e.findings?.length ? `<div class="ext-findings"><h4>What Lean caught</h4><ul class="findings-list">${e.findings.map(f => `<li>${formatDoc(f)}</li>`).join('')}</ul></div>` : ''}
      ${apiChips ? `<div class="ext-apis"><h4>GameTheoryLib APIs used</h4><div class="api-chips">${apiChips}</div></div>` : ''}
      <div class="paper-links">${links}</div>
    </li>`
  })
  return `<section class="paper paper-external" id="external"><h2>Papers using GameTheoryLib</h2>
    <p>The authors maintain and check these formalizations in their own repositories. They are not part of our build or axiom audit.</p>
    <ul class="ext-grid">${rows.join('')}</ul></section>`
}
