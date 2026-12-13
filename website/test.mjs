import { built } from './build.mjs'
import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { catalog, root } from './lib/catalog.mjs'
import { page, source } from './lib/html.mjs'

const data = catalog()
const dist = root + 'website/dist/'
const read = file => readFileSync(dist + file, 'utf8')
const decode = html => html.replace(/<[^>]*>/g, '').replaceAll('&lt;', '<')
  .replaceAll('&gt;', '>').replaceAll('&quot;', '"').replaceAll('&amp;', '&')

test('each local page, script, image and fragment resolves', () => {
  const pages = new Map([...built].filter(f => f.endsWith('.html')).map(f => [f, read(f)]))
  for (const [file, html] of pages) {
    assert.match(html, /<h1(?: |>)/, file)
    for (const [, url] of html.matchAll(/(?:href|src)="([^"]+)"/g)) {
      if (url.startsWith('https://')) continue
      const [path, fragment] = url.split('#')
      const target = path || file
      assert.ok(built.has(target), file + ' → ' + url)
      if (fragment) {
        const dest = pages.get(target)
        const decoded = decodeURIComponent(fragment)
        assert.ok(dest.includes(`id="${decoded}"`) || dest.includes(`data-detail="${decoded}"`), file + ' → ' + url)
      }
    }
  }
})

test('all local declarations have exact excerpts, doc-backed summaries and source links', () => {
  assert.equal(data.byId.size, data.items.length)
  assert.equal(data.byId.get('Lean4Games.DynamicGame.instFiniteHistory').kind, 'Instance')
  for (const f of data.files) {
    assert.equal(read(f.name + '.lean'), f.source)
    const lines = [...read(source(f)).matchAll(/class="line" id="L\d+"><a [^>]+>\d+<\/a>(.*)<\/span>/g)]
    assert.equal(lines.map(m => decode(m[1])).join('\n'), f.source.trimEnd())
  }
  for (const d of data.items) {
    const html = read(page(d))
    const excerpt = [...html.matchAll(/<code>([\s\S]*?)<\/code>/g)].map(m => decode(m[1]))
    const lines = d.file.source.split('\n')
    assert.ok(lines[d.line - 1].includes(d.name) || d.kind === 'Instance', d.id)
    assert.ok(excerpt.includes(lines.slice(d.line - 1, d.end).join('\n')), d.id)
    assert.ok(excerpt.includes(d.type), d.id)
    assert.ok(html.includes(source(d.file, d.line)), d.id)
    assert.ok(d.summary.length > 0, d.id)
  }
})

test('every declaration uses only expected axioms and headline audit reports are valid', () => {
  const audited = [...data.audit.matchAll(/^#print axioms\s+(\S+)/gm)].map(m => m[1])
  assert.ok(audited.length > 0)
  for (const id of audited) {
    assert.ok(data.byId.has(id), 'Stale #print axioms entry in Audit.lean: ' + id)
  }
  for (const d of data.items) assert.deepEqual(d.unexpected, [], d.id)
})

test('core game models, zero-sum bridge and dominance proofs are local and linked', () => {
  const game = data.files.find(f => f.name === 'Lean4Games.Core.StrategicGame')
  const twoPlayer = data.files.find(f => f.name === 'Lean4Games.Core.TwoPlayer')
  const dominance = data.files.find(f => f.name === 'Lean4Games.Dynamics.Dominance')
  for (const [file, names] of [
    [game, ['StrategicGame', 'StrategicGame.Profile', 'StrategicGame.deviate',
      'StrategicGame.IsBestResponse', 'StrategicGame.IsNashEquilibrium', 'StrategicGame.IsStrictNashEquilibrium']],
    [twoPlayer, ['TwoPlayerGame', 'ZeroSumGame', 'ZeroSumGame.IsSaddlePoint',
      'ZeroSumGame.isSaddlePoint_iff_isNashEquilibrium']],
    [dominance, ['StrategicGame.StrictlyDominated', 'StrategicGame.Survives',
      'StrategicGame.IsDominanceSolvable', 'StrategicGame.IsNashEquilibrium.survives']],
  ]) {
    for (const name of names) {
      const item = data.byId.get('Lean4Games.' + name)
      assert.ok(item, 'Missing declaration: ' + name)
      assert.equal(item.file, file, name)
      assert.ok(read(page(item)).includes(source(file, item.line)), name)
    }
  }
  const proof = data.byId.get('Lean4Games.StrategicGame.IsNashEquilibrium.survives')
  assert.ok(proof.uses.includes('Lean4Games.bestReply_survives_succ'))
  assert.ok(data.byId.get('Lean4Games.nash_eq_of_dominanceSolvable').uses.includes(proof.id))
})

test('dependency graph preserves proof paths and provides pillar and module views', () => {
  const html = read('dependencies.html')
  // Extract the main "proofs" overview and the "modules" view separately.
  const proofsBlock = html.match(/<div data-view="proofs">([\s\S]*?)<\/div>\s*<div data-view="pillar-/)?.[1]
  const modulesBlock = html.match(/<div data-view="modules" hidden>([\s\S]*?)<\/div>\s*<div data-view="local"/)?.[1]
  assert.ok(proofsBlock, 'Missing proofs view')
  assert.ok(modulesBlock, 'Missing modules view')
  for (const pillar of data.pillars) {
    assert.ok(html.includes(`data-view="pillar-${pillar}"`), 'Missing pillar view: ' + pillar)
  }

  const parseEdges = block => new Map([...block.matchAll(/class="node" href="#([^"]+)" data-uses="([^"]*)"/g)]
    .map(([, id, uses]) => [id, uses.split(' ').filter(Boolean)]))
  const edges = parseEdges(proofsBlock)
  const modEdges = parseEdges(modulesBlock)

  function trace(id, parents, seen = new Set()) {
    for (const p of parents(id)) {
      if (seen.has(p)) continue
      seen.add(p)
      trace(p, parents, seen)
    }
    return seen
  }
  for (const d of data.theorems) {
    assert.ok(edges.has(d.id), 'Missing theorem node: ' + d.id)
    const lean = id => data.byId.get(id).dependencies.map(p => p.id).filter(p => edges.has(p))
    assert.deepEqual(trace(d.id, id => edges.get(id)), trace(d.id, lean), d.id)
    assert.ok(edges.get(d.id).every(id => lean(d.id).includes(id)))
  }
  // The graph omits shortcuts to MatchingPennies and to Minimax's imports.
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples'), [
    'module-Lean4Games.Examples.BackupPower', 'module-Lean4Games.Examples.CoupledQuadratic',
    'module-Lean4Games.Examples.MatchingPenniesExit', 'module-Lean4Games.Examples.Minimax',
    'module-Lean4Games.Examples.MixedMatchingPennies',
    'module-Lean4Games.Examples.QuadraticMinimax', 'module-Lean4Games.Examples.SignCancellation',
    'module-Lean4Games.Examples.SignInvariance', 'module-Lean4Games.Examples.Stackelberg',
    'module-Lean4Games.Examples.TwoRoute',
  ])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.BackupPower'), [
    'module-Lean4Games.Core.TwoPlayer', 'module-Lean4Games.Dynamic.FeedbackNash',
  ])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.CoupledQuadratic'), [
    'module-Lean4Games.Core.VariationalInequality',
  ])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.Minimax'), [
    'module-Lean4Games.Dynamic.Minimax', 'module-Lean4Games.Examples.MatchingPennies',
  ])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.MixedMatchingPennies'), [
    'module-Lean4Games.Examples.MatchingPennies', 'module-Lean4Games.ZeroSum.Minimax',
  ])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.QuadraticMinimax'), ['module-Lean4Games.ZeroSum.Minimax'])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.SignCancellation'), [
    'module-Lean4Games.Dynamic.Guarantees', 'module-Lean4Games.Examples.MatchingPennies',
  ])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.SignInvariance'), [
    'module-Lean4Games.Dynamic.Reachability', 'module-Lean4Games.Information.InvariantCover',
  ])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.MatchingPennies'), ['module-Lean4Games.ZeroSum.SaddlePoint'])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.MatchingPenniesExit'), ['module-Lean4Games'])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.Stackelberg'), ['module-Lean4Games.Core.Stackelberg'])
  assert.deepEqual(modEdges.get('module-Lean4Games.ZeroSum.Stackelberg'), [
    'module-Lean4Games.Core.Stackelberg', 'module-Lean4Games.ZeroSum.SaddlePoint',
  ])
  assert.deepEqual(modEdges.get('module-Lean4Games.Examples.TwoRoute'), ['module-Lean4Games.Dynamics.Congestion'])
  assert.deepEqual(edges.get('Lean4Games.Examples.MatchingPennies.no_pure_saddle'), [
    'Lean4Games.Examples.MatchingPennies.lowerValue_eq_zero',
    'Lean4Games.Examples.MatchingPennies.upperValue_eq_one',
    'Lean4Games.ZeroSumGame.lowerValue_eq_upperValue_iff',
  ])
  assert.deepEqual(edges.get('Lean4Games.Examples.MatchingPennies.uniform_saddle'), [
    'Lean4Games.Examples.MatchingPennies.expectedCost_uniform_left',
    'Lean4Games.Examples.MatchingPennies.expectedCost_uniform_right',
  ])
  assert.deepEqual(edges.get('Lean4Games.ZeroSumGame.mixed_minimax'), [
    'Lean4Games.ZeroSumGame.exists_mixed_saddlePoint', 'Lean4Games.ZeroSumGame.mixed_values_eq',
  ])
  assert.ok(edges.get('Lean4Games.ZeroSumGame.exists_mixed_saddlePoint')
    .includes('Lean4Games.ZeroSumGame.exists_isSaddlePointOn'))
  assert.ok(edges.get('Lean4Games.Examples.QuadraticMinimax.exists_saddle_iff')
    .includes('Lean4Games.ZeroSumGame.exists_isSaddlePointOn'))
  assert.deepEqual(edges.get('Lean4Games.Examples.MatchingPenniesExit.unique_nash'), [
    'Lean4Games.Examples.MatchingPenniesExit.solvable', 'Lean4Games.existsUnique_nash_of_dominanceSolvable',
  ])
  assert.deepEqual(edges.get('Lean4Games.Examples.MatchingPenniesExit.no_generalizedOrdinalPotential'), [
    'Lean4Games.Examples.MatchingPenniesExit.improvement_cycle',
  ])
  const convergence = edges.get('Lean4Games.StrategicGame.IsGeneralizedOrdinalPotential.converges')
  assert.ok(convergence.includes('Lean4Games.StrategicGame.IsGeneralizedOrdinalPotential.length_lt_card'))
  assert.ok(convergence.includes('Lean4Games.isNash_iff_no_improvement'))
  const routes = trace('Lean4Games.Examples.TwoRoute.isNashEquilibrium_iff', id => edges.get(id))
  assert.ok(routes.has('Lean4Games.CongestionGame.isExactPotential_rosenthalPotential'))
  assert.ok(routes.has('Lean4Games.Examples.TwoRoute.potential_eq'))
  const commitment = trace('Lean4Games.TwoPlayerGame.nash_payoff_le_stackelbergValue', id => edges.get(id))
  assert.ok(commitment.has('Lean4Games.TwoPlayerGame.isNashEquilibrium_iff'))
  assert.ok(commitment.has('Lean4Games.TwoPlayerGame.exists_isStackelbergEquilibrium'))
  const security = trace('Lean4Games.ZeroSumGame.stackelbergValue_eq_neg_upperValue', id => edges.get(id))
  assert.ok(security.has('Lean4Games.ZeroSumGame.upperValue_le_iff'))
  assert.ok(security.has('Lean4Games.ZeroSumGame.exists_cost_le_upperValue'))
  const advantage = trace('Lean4Games.Examples.Stackelberg.strict_advantage', id => edges.get(id))
  assert.ok(advantage.has('Lean4Games.Examples.Stackelberg.investment_nash_iff'))
  assert.ok(advantage.has('Lean4Games.Examples.Stackelberg.investment_equilibrium'))
  const ties = trace('Lean4Games.Examples.Stackelberg.pessimistic_lt_optimistic', id => edges.get(id))
  assert.ok(ties.has('Lean4Games.Examples.Stackelberg.optimistic_equilibrium'))
  assert.ok(ties.has('Lean4Games.Examples.Stackelberg.pessimistic_equilibrium'))
  const quadratic = trace('Lean4Games.Examples.CoupledQuadratic.isNashEquilibrium_iff', id => edges.get(id))
  assert.ok(quadratic.has('Lean4Games.ConstrainedGame.isNashEquilibrium_iff_solvesVI'))
  assert.ok(quadratic.has('Lean4Games.isMaxOn_iff_fderiv_nonpos'))
  assert.ok(quadratic.has('Lean4Games.contractingWith_projectedStep'))
  assert.ok(quadratic.has('Lean4Games.lipschitzWith_metricProjection'))
  const guarantee = trace('Lean4Games.DynamicGame.Refinement.canGuarantee', id => edges.get(id))
  assert.ok(guarantee.has('Lean4Games.DynamicGame.Refinement.lift_observe'))
  assert.ok(guarantee.has('Lean4Games.DynamicGame.Refinement.jointAction_lift'))
  const signs = trace('Lean4Games.Examples.SignCancellation.feedback_lt_openLoop', id => edges.get(id))
  assert.ok(signs.has('Lean4Games.Examples.SignCancellation.openLoop_forced'))
  assert.ok(signs.has('Lean4Games.Examples.SignCancellation.cancel_cost'))
  const minimax = trace('Lean4Games.DynamicGame.canGuarantee_iff_minimaxValue_le', id => edges.get(id))
  assert.ok(minimax.has('Lean4Games.DynamicGame.costToGo_zero'))
  assert.ok(minimax.has('Lean4Games.DynamicGame.minimaxValue_castSucc'))
  assert.ok(minimax.has('Lean4Games.DynamicGame.costToGo_le_of_control'))
  assert.ok(minimax.has('Lean4Games.DynamicGame.le_costToGo_of_response'))
  const timing = trace('Lean4Games.Examples.Minimax.move_order_gap', id => edges.get(id))
  assert.ok(timing.has('Lean4Games.DynamicGame.minimaxValue_one'))
  assert.ok(timing.has('Lean4Games.Examples.MatchingPennies.upperValue_eq_one'))
  assert.ok(timing.has('Lean4Games.Examples.MatchingPennies.lowerValue_eq_zero'))
  const feedback = trace('Lean4Games.Examples.BackupPower.feedback_nash', id => edges.get(id))
  assert.ok(feedback.has('Lean4Games.DynamicGame.isFeedbackNash_of_stageNash'))
  assert.ok(feedback.has('Lean4Games.DynamicGame.costToGo_eq_of_feedback'))
  assert.ok(feedback.has('Lean4Games.DynamicGame.le_costToGo_of_stageNash'))
  assert.ok(feedback.has('Lean4Games.DynamicGame.profileRule_update'))
  assert.ok(edges.get('Lean4Games.Examples.BackupPower.plan_not_nash_at_outage')
    .includes('Lean4Games.Examples.BackupPower.repair_improves'))
  for (const result of ['mem_safetySet_iff', 'mem_reachSet_iff']) {
    assert.ok(edges.get('Lean4Games.DynamicGame.' + result)
      .includes('Lean4Games.DynamicGame.canReachSafely_iff_of_recursion'))
  }
  const invariant = trace('Lean4Games.DynamicGame.isGreatest_safetySet', id => edges.get(id))
  assert.ok(invariant.has('Lean4Games.DynamicGame.safetySet_stabilizes'))
  assert.ok(invariant.has('Lean4Games.DynamicGame.IsControlledInvariant.subset_safetySet'))
  const cover = trace('Lean4Games.Examples.SignInvariance.one_message_fails', id => edges.get(id))
  assert.ok(cover.has('Lean4Games.DynamicGame.canMaintainWith_iff_cover'))
  assert.ok(cover.has('Lean4Games.Examples.SignInvariance.safeRegion_eq'))
  const safety = trace('Lean4Games.Examples.SignInvariance.safetySet_eq', id => edges.get(id))
  assert.ok(safety.has('Lean4Games.Examples.SignInvariance.two_messages_suffice'))
  assert.ok(safety.has('Lean4Games.Examples.SignInvariance.transition_encode'))
})

test('Lean payoffs support the illustrated subgame, elimination rounds and four strict moves', () => {
  const board = data.payoffs
  assert.deepEqual(board.slice(0, 2), [[[1,0],[0,1]], [[0,1],[1,0]]])
  const rounds = ([rows, cols]) => [
    rows.filter(r => !rows.some(s => cols.every(c => board[s][c][0] > board[r][c][0]))),
    cols.filter(c => !cols.some(d => rows.every(r => board[r][d][1] > board[r][c][1]))),
  ]
  const first = rounds([[0,1,2], [0,1]])
  assert.deepEqual(first, [[2], [0,1]])
  assert.deepEqual(rounds(first), [[2], [0]])
  assert.deepEqual(board[2], [[2,1], [2,0]])
  const cycle = [0,1,3,2,0]
  for (const [i, start] of cycle.slice(0, -1).entries()) {
    const mover = 1 - i % 2
    assert.equal(board.flat()[start][mover], 0)
    assert.equal(board.flat()[cycle[i + 1]][mover], 1)
  }
})
