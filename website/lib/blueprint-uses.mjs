// The `\uses` arrows of the blueprint are written by hand. test.mjs compares them with Lean.

/** Arrows that Lean does not support, kept because the written statement or proof relies on them. */
export const proseArrows = {
  'def:stackelberg -> def:strategic-game (statement)':
    'A two-player game is a strategic game, but Lean has a separate structure for it.',
  'def:learning-dynamics -> def:dual-averaging (statement)':
    'It chooses the payoff vectors of dual averaging. Lean states the resulting recursion directly.',
  'prop:four-cycle-examples -> prop:matching-pennies-no-pure (statement)':
    'That proposition introduces matching pennies. Its Lean names are theorems, not the game.',
  'thm:graph-helmholtz -> def:payoff-space (statement)':
    'The edge flows have the product of that definition. Lean uses any finite graph.',
  'prop:hodge-examples -> prop:potential-examples (statement)':
    'Part (2) decomposes the two-route game of that proposition. Its Lean names are theorems, not the game.',
  'prop:sign-invariance -> thm:reachability-safety-iff (statement)':
    'Part (2) reads the computed sets as what a policy can enforce, which is that theorem.',
  'prop:public-inspection -> prop:noisy-dilemma (statement)':
    'It takes the game and the probabilities p, q and r from that proposition.',
  'prop:private-dilemma -> prop:noisy-dilemma (statement)':
    'It takes the payoffs of the dilemma from that proposition.',
  'prop:persuasion-and-cheaptalk-examples -> thm:cheap-talk-babbling-and-commitment (statement)':
    'Part (2) compares an equilibrium with babbling, which that theorem describes.',
  'prop:cmop-roads -> cor:game-helmholtz (proof)':
    'The written proof splits the flow as in that corollary. Lean uses the components of the Hodge decomposition.',
  'cor:extensive-zerosum-saddle -> prop:saddle-iff-nash (proof)':
    'The written proof turns the equilibrium into a saddle point. Lean compares the payoffs directly.',
  'cor:extensive-zerosum-saddle -> thm:pure-saddle-iff (proof)':
    'The written proof cites that theorem. Lean uses `IsSaddlePoint.values_eq`, which it does not list.',
}

/** Definitions that a Lean statement names, left out of the `\uses` of its blueprint statement. */
export const omittedArrows = {
  'def:trajectory-measure -> def:stochastic-game':
    'It lists the states, actions and transitions that it needs. The arrow would close a cycle, since the discounted cost is an expectation over trajectories.',
}

const statements = 'definition|theorem|lemma|proposition|corollary|example|remark'
const names = raw => raw.split(',').map(s => s.trim()).filter(Boolean)
const macro = (text, name) => [...text.matchAll(new RegExp(`\\\\${name}\\{([^}]*)\\}`, 'g'))].flatMap(m => names(m[1]))

/** Removes LaTeX comments, which run from an unescaped `%` to the end of the line. */
export function stripTexComments(text) {
  return text.split(/\r?\n/).map(line => line.replace(/(?<!\\)%.*$/, '')).join('\n')
}

/**
 * Reads the labelled statements of the blueprint. Each has the Lean names of its `\lean`, the
 * labels in the `\uses` of its statement, and those in the `\uses` of its proof. A proof belongs
 * to the statement before it, unless `\proves` names another one.
 */
export function blueprintNodes(texts) {
  const nodes = new Map()
  const proofs = []
  for (const text of texts) {
    let last
    for (const [, kind, body] of stripTexComments(text).matchAll(new RegExp(`\\\\begin\\{(${statements}|proof)\\}([\\s\\S]*?)\\\\end\\{\\1\\}`, 'g'))) {
      if (kind === 'proof') {
        const label = macro(body, 'proves')[0] ?? last
        if (!label) throw new Error('A blueprint proof has no labelled statement before it')
        proofs.push([label, macro(body, 'uses')])
        continue
      }
      last = macro(body, 'label')[0]
      if (last) nodes.set(last, { label: last, kind, lean: macro(body, 'lean'), statement: macro(body, 'uses'), proof: [] })
    }
  }
  for (const [label, uses] of proofs) nodes.get(label)?.proof.push(...uses)
  return nodes
}

/** Everything that the given declarations reach in Lean, including themselves. */
function closure(ids, byId) {
  const seen = new Set()
  const todo = [...ids]
  while (todo.length) {
    const id = todo.pop()
    if (seen.has(id)) continue
    seen.add(id)
    todo.push(...(byId.get(id)?.resolvedUses ?? []))
  }
  return seen
}

/** Returns one message per problem that has no reason in `allowed`, and per entry that is stale. */
function withExceptions(found, allowed, stale) {
  const problems = [...found].filter(([arrow]) => !allowed[arrow]?.trim()).map(([arrow, why]) => `${arrow}: ${why}`)
  for (const arrow of Object.keys(allowed)) {
    if (!found.has(arrow)) problems.push(`${arrow}: remove this exception, since ${stale}`)
  }
  return problems
}

/**
 * Compares the `\uses` arrows with Lean. An arrow is supported when the declarations of its source
 * reach a declaration of its target. `allowed` maps `source -> target (statement|proof)` to the
 * reason for keeping an arrow that Lean does not support.
 */
export function unsupportedArrows(nodes, byId, allowed = {}) {
  const found = new Map()
  for (const node of nodes.values()) {
    const reached = closure(node.lean, byId)
    for (const part of ['statement', 'proof']) {
      for (const target of node[part]) {
        if (nodes.get(target)?.lean.some(id => reached.has(id))) continue
        found.set(`${node.label} -> ${target} (${part})`, `no Lean declaration of ${node.label} depends on ${target}`)
      }
    }
  }
  return withExceptions(found, allowed, 'the arrow is gone or Lean supports it')
}

/** Returns the labels along a cycle of `\uses` arrows, or `null` if there is none. */
export function findCycle(nodes) {
  const done = new Set()
  const path = []
  function visit(label) {
    if (path.includes(label)) return [...path.slice(path.indexOf(label)), label]
    if (done.has(label)) return null
    path.push(label)
    const node = nodes.get(label)
    for (const target of node ? [...node.statement, ...node.proof] : []) {
      const cycle = visit(target)
      if (cycle) return cycle
    }
    path.pop()
    done.add(label)
    return null
  }
  for (const label of nodes.keys()) {
    const cycle = visit(label)
    if (cycle) return cycle
  }
  return null
}

/**
 * Finds definitions that a Lean statement names directly, but that its blueprint node does not reach
 * through the `\uses` of statements. Only targets in a `definition` count, so what only a Lean proof
 * needs is not reported. `allowed` maps `source -> target` to the reason for leaving the arrow out.
 */
export function missingArrows(nodes, byId, allowed = {}) {
  const owners = new Map()
  for (const node of nodes.values()) {
    if (node.kind !== 'definition') continue
    for (const id of node.lean) owners.set(id, [...(owners.get(id) ?? []), node.label])
  }
  const found = new Map()
  for (const node of nodes.values()) {
    const reached = new Set()
    const todo = [node.label]
    while (todo.length) {
      const label = todo.pop()
      if (reached.has(label)) continue
      reached.add(label)
      todo.push(...(nodes.get(label)?.statement ?? []))
    }
    for (const id of node.lean) {
      for (const used of byId.get(id)?.statementUses ?? []) {
        const labels = owners.get(used)
        if (!labels || labels.some(label => reached.has(label))) continue
        found.set(`${node.label} -> ${labels[0]}`, `add it to the \\uses of the statement, since ${id} uses ${used}`)
      }
    }
  }
  return withExceptions(found, allowed, 'the arrow is there or Lean does not need it')
}
