import { codebox, esc, formatDoc, icon, link, repo } from './html.mjs'
import external from './papers/external.mjs'

const badgeSnippet = `[![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/)`
const papersArchiveRepo = 'https://github.com/GameTheoryLib/papers'

/** Closing box of `papers.html` and `formalize.html`: single submission home in `GameTheoryLib/papers`. */
export function shareBox() {
  return `<section class="paper-invite" id="share"><h2>Submit your paper</h2>
    <p>All community paper formalizations go through ${link(papersArchiveRepo, 'GameTheoryLib/papers')} (reviewed by maintainers — never auto-merged). Submit a version-pinned folder (<code>papers/&lt;Key&gt;/</code>) via pull request so CI verifies zero <code>sorry</code> and standard axioms and publishes your Audit Report and Blueprint Graph at <code>gametheorylib.org/papers/&lt;Key&gt;/</code> — or open an issue there if you prefer help packaging your files or linking your own repository.</p>
    <div class="paper-invite-actions"><a class="button primary" href="${papersArchiveRepo}/blob/main/CONTRIBUTING.md" target="_blank" rel="noopener">Submit a paper (PR) ${icon('north', 14)}</a>
    <a class="button" href="${papersArchiveRepo}/issues/new?template=submit-paper.yml" target="_blank" rel="noopener">Submit via issue ${icon('north', 14)}</a></div>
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
    const folder = e.folder ? `/${e.folder}` : ''
    const blob = p => `${base}/blob/${e.commit}${folder}/${p}`
    const c = e.counts ?? {}

    for (const id of e.uses ?? []) {
      if (data && !data.byId.get(id)) {
        throw new Error(`Unknown GameTheoryLib declaration ${id} in external paper ${e.key ?? e.title}`)
      }
    }

    const primaryBtns = [
      e.reportUrl && https(e.reportUrl) ? `<a class="button primary" href="${esc(e.reportUrl)}" target="_blank" rel="noopener">Audit report ${icon('north', 13)}</a>` : '',
      e.graphUrl && https(e.graphUrl) ? `<a class="button" href="${esc(e.graphUrl)}" target="_blank" rel="noopener">Dependency graph ${icon('north', 13)}</a>` : '',
    ].filter(Boolean).join('')

    const links = [
      primaryBtns,
      link(esc(e.paper), 'Paper'),
      e.preprint && https(e.preprint) ? link(esc(e.preprint), 'Preprint') : '',
      link(esc(`${base}/tree/${e.commit}${folder}`), `Lean code at ${e.commit.slice(0, 7)}`),
      e.notesPath ? link(esc(blob(e.notesPath)), 'Notes & errata') : '',
      e.auditPath ? link(esc(blob(e.auditPath)), 'Blind LaTeX audit') : '',
      e.checkPath ? link(esc(blob(e.checkPath)), 'Axiom check') : '',
    ].filter(Boolean).join('')

    const tags = e.tags ?? []
    const tagRow = tags.length
      ? `<div class="paper-tags" aria-label="Subjects">${tags.map(t =>
        `<button type="button" class="paper-tag" data-topic-pick="${esc(t.toLowerCase())}">${esc(t)}</button>`
      ).join('')}</div>`
      : ''

    const metaBadges = [
      `<span class="score-pill score-fixed">${e.archived ? 'Community archive' : 'Community'}</span>`,
      c.proved ? `<span class="score-pill score-meta">${c.proved} proved</span>` : '',
      c.counterexamples ? `<span class="score-pill score-counter">${c.counterexamples} counterexample${c.counterexamples === 1 ? '' : 's'}</span>` : '',
      e.lean ? `<span class="score-pill score-meta">Lean v${esc(e.lean)}</span>` : '',
    ].filter(Boolean).join('')

    const searchTerms = [
      e.key, e.title, ...e.authors, e.venue, String(e.year), e.formalizer, e.result,
      ...tags, ...(e.findings ?? []), ...(e.uses ?? []),
    ].filter(Boolean).join(' ').toLowerCase()

    const findingsDrawer = e.findings?.length
      ? `<details class="paper-map-details">
          <summary>
            <span>What Lean caught (${e.findings.length} highlight${e.findings.length === 1 ? '' : 's'}${c.fixed ? ` · ${c.fixed} fixed` : ''})</span>
            <span class="paper-map-hint">Expand findings</span>
          </summary>
          <div class="paper-findings-body">
            <ul class="findings-list">${e.findings.map(f => `<li>${formatDoc(f)}</li>`).join('')}</ul>
          </div>
        </details>`
      : ''

    return `<li class="paper-card ext-card"${e.key ? ` id="${esc(e.key)}"` : ''} data-paper-kind="community" data-paper-tags="${esc(tags.map(t => t.toLowerCase()).join('|'))}" data-paper-search="${esc(searchTerms)}">
      <div class="paper-card-head">
        ${(e.venue || metaBadges) ? `<div class="ext-card-top">
          <span class="paper-source">${e.key ? `<a class="paper-key-link" href="#${esc(e.key)}">${esc(e.key)}</a> · ` : ''}${esc(e.venue ? `${e.venue} (${e.year})` : String(e.year))}</span>
          ${metaBadges ? `<span class="ext-badges">${metaBadges}</span>` : ''}
        </div>` : ''}
        <h3>${esc(e.title)} (${e.year})</h3>
        <p class="paper-authors">${esc(e.authors.join(' · '))}${e.formalizer ? ` · Formalized by <strong>@${esc(e.formalizer)}</strong>` : ''}</p>
        ${tagRow}
        <p>${esc(e.result)}</p>
        <div class="paper-links">${links}</div>
      </div>
      ${findingsDrawer}
    </li>`
  })
  return `<section class="papers-group paper-external" id="external" data-paper-section="community">
    <div class="paper-group-head">
      <h2>Standalone community papers</h2>
      <p>Formalized using <code>GameTheoryLib</code> in external repositories or in <code>GameTheoryLib/papers</code>. Maintained by their authors; they are not part of our build or axiom audit.</p>
    </div>
    <ul class="ext-grid">${rows.join('')}</ul></section>`
}
