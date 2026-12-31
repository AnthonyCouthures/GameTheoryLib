import { icon, layout, repo } from './html.mjs'
import { authorItems } from './home.mjs'
import { projectMeta } from './meta.mjs'

/** A short page about the project, linked from the footer. */
export function about(data) {
  const { contact } = projectMeta.links
  const external = (href, label) => `<a href="${href}" target="_blank" rel="noopener">${label} ${icon('north', 12)}</a>`
  return layout(data, 'about', 'About', 'A free, open-source library of machine-checked game theory.', `<div class="wrap page">
  <article class="about">
    <h2>The project</h2>
    <p>GameTheoryLib collects definitions and theorems of game theory, written in Lean 4 so that a computer checks every proof. It covers strategic, dynamic, repeated and coalitional games, with links to control, optimization and information theory.</p>
    <p>It is for researchers and students who want to use, check or extend these results. Everything is free under the ${external(`${repo}/blob/main/LICENSE`, 'Apache 2.0 license')}.</p>
    <h2>Authors</h2>
    <ul class="author-list">${authorItems()}</ul>
    <p>To use the library in your work, see <a href="index.html#cite">how to cite it</a>.</p>
    <h2>Contact</h2>
    <p>For questions, corrections and ideas, ${contact ? `write to <a href="mailto:${contact}">${contact}</a> or ` : ''}${external(`${repo}/issues`, 'open an issue on GitHub')}. To add a result, start with the ${external(`${repo}/blob/main/CONTRIBUTING.md`, 'contributing guide')}.</p>
    <h2>Lean</h2>
    <p>GameTheoryLib is written in the ${external('https://lean-lang.org/', 'Lean programming language and proof assistant')}. It is an independent project, not affiliated with or endorsed by Lean FRO.</p>
    <p>The GameTheoryLib logo was inspired by the ${external('https://lean-lang.org/logos/', 'Lean logo')}, which was ${external('https://leanprover.zulipchat.com/#narrow/channel/270676-lean4/topic/.E2.9C.94.20Font.20of.20Lean.20Logo/near/444895487', 'originally designed')} by ${external('https://soonhokong.github.io/', 'Soonho Kong')} in 2013.</p>
  </article></div>`, [], { path: 'about.html' })
}
