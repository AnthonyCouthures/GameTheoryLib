import { esc, layout, modulePage, page, source } from './html.mjs'
import { descriptions, modules as moduleNotes } from './notes.mjs'
import { readOutline } from './outline.mjs'

function rankOrder(a, b) {
  return (a.order ?? 100) - (b.order ?? 100)
    || (a.file?.order ?? 100) - (b.file?.order ?? 100)
    || (a.file?.name ?? '').localeCompare(b.file?.name ?? '', 'en')
    || (a.line ?? 0) - (b.line ?? 0)
    || a.id.localeCompare(b.id, 'en')
}

const pillarAccents = {
  MathlibExtras: '#2b6cb0',
  NormalForm: '#9c1963',
  Dynamic: '#4d227a',
  ExtensiveForm: '#7b2c6f',
  Information: '#086b68',
  Repeated: '#321963',
  MeanField: '#1f6f43',
  Coalitional: '#8a3a1c',
  Population: '#55651a',
  Examples: '#9a5b13',
  Papers: '#60518c',
}

function subgroupOf(fileName, pillar) {
  const prefix = `GameTheoryLib.${pillar}.`
  if (!fileName.startsWith(prefix)) return ''
  const rest = fileName.slice(prefix.length)
  const parts = rest.split('.')
  return parts.length > 1 ? parts[0] : ''
}

const keepCaps = new Set([
  'VI', 'LP', 'LQ', 'DP', 'CCE', 'H∞', 'PiL2', 'Nash', 'Kuhn', 'Shapley', 'Stackelberg',
  'Hodge', 'Schur', 'Markov', 'Bellman', 'Blackwell', 'Radner', 'Riccati', 'Sion', 'Rosenthal',
])

const properWords = {
  nash: 'Nash',
  kuhn: 'Kuhn',
  shapley: 'Shapley',
  stackelberg: 'Stackelberg',
  hodge: 'Hodge',
  schur: 'Schur',
  markov: 'Markov',
  bellman: 'Bellman',
  blackwell: 'Blackwell',
  radner: 'Radner',
  riccati: 'Riccati',
  sion: 'Sion',
  rosenthal: 'Rosenthal',
  vi: 'VI',
  lq: 'LQ',
  lp: 'LP',
  dp: 'DP',
  defs: 'definitions',
  cce: 'CCE',
  hinf: 'H∞',
  ce: 'CE',
  pmf: 'PMF',
  frank: 'Frank',
  wolfe: 'Wolfe',
  ky: 'Ky',
  fan: 'Fan',
  hart: 'Hart',
  mas: 'Mas',
  colell: 'Colell',
}

function humanizeSegment(seg) {
  if (seg === 'PiL2') return 'PiL2'
  if (seg === 'StdSimplex') return 'Standard simplex'
  if (seg === 'Defs') return 'Core definitions'
  const words = seg
    .replace(/([a-z0-9])([A-Z])/g, '$1 $2')
    .replace(/([A-Z]+)([A-Z][a-z])/g, '$1 $2')
    .split(/\s+/)
  return words.map((w, i) => {
    const lower = w.toLowerCase()
    if (properWords[lower]) return properWords[lower]
    return i === 0 || keepCaps.has(w) ? w : lower
  }).join(' ')
}

function shortModuleLabel(file, role) {
  const curated = moduleNotes[file.name]?.title
  if (curated) return curated
  const segs = file.name.split('.')
  if (role === 'umbrella') return segs.length === 1 ? 'GameTheoryLib (root)' : `${segs.at(-1)} (umbrella)`
  return humanizeSegment(segs.at(-1))
}

const theoremPhraseMap = {
  iff: 'iff',
  eq: '=',
  ne: '≠',
  le: '≤',
  lt: '<',
  ge: '≥',
  gt: '>',
  of: 'from',
  nonneg: '≥ 0',
  pos: '> 0',
  zero: 'zero',
  succ: 'at step n+1',
  mem: 'membership in',
  exists: 'existence of',
  existsUnique: 'uniqueness of',
  not: 'no',
  no: 'no',
  isNashEquilibrium: 'Nash equilibrium',
  isMixedNashEquilibrium: 'mixed Nash equilibrium',
  isStrictNashEquilibrium: 'strict Nash equilibrium',
  isBestResponse: 'best response',
  isSaddlePoint: 'saddle point',
  isSaddlePointOn: 'constrained saddle point',
  isStackelbergEquilibrium: 'Stackelberg equilibrium',
  isFeedbackNash: 'feedback Nash',
  isFeedbackSaddle: 'feedback saddle',
  isExactPotential: 'exact potential',
  isApproxCCE: 'approximate CCE',
  isDominanceSolvable: 'dominance-solvable',
  isGreatest: 'greatest',
  isLeast: 'least',
  symm: 'symmetry',
  mono: 'monotonicity',
  anti: 'antitonicity',
  unique: 'uniqueness',
  solvesVI: 'solves VI',
  mixedExtension: 'mixed extension',
  safetySet: 'safety set',
  reachSet: 'reachability set',
  costToGo: 'cost-to-go',
  minimaxValue: 'minimax value',
  lowerValue: 'lower value',
  upperValue: 'upper value',
  stackelbergValue: 'Stackelberg value',
  rosenthalPotential: 'Rosenthal potential',
  expectedPayoff: 'expected payoff',
  behavioralOutcome: 'behavioral outcome',
  mixedOutcome: 'mixed outcome',
  stageNash: 'stage Nash',
  stageSaddle: 'stage saddle',
  canGuarantee: 'cost guarantee',
  canMaintainWith: 'invariance maintenance',
  matchingPennies: 'Matching Pennies',
  twoRoute: 'Two-Route',
  entryDeterrence: 'Entry Deterrence',
  backupPower: 'Backup Power',
  mixedMinimax: 'mixed minimax',
  perfectRecall: 'perfect recall',
}

const flagshipTitles = {
  'GameTheoryLib.ExtensiveGame.kuhn': 'Kuhn’s equivalence theorem',
  'GameTheoryLib.ZeroSumGame.mixed_minimax': 'von Neumann’s minimax theorem',
  'GameTheoryLib.ZeroSumGame.exists_mixed_saddlePoint': 'Mixed saddle-point existence',
  'GameTheoryLib.ZeroSumGame.exists_isSaddlePointOn': 'Sion’s minimax theorem',
  'GameTheoryLib.ZeroSumStochasticGame.contracting_shapley': 'Shapley operator contraction',
  'GameTheoryLib.ZeroSumStochasticGame.exists_stationary_saddle': 'Stationary saddle existence',
  'GameTheoryLib.NoRegret.externalRegret_hedge_tuned_le': 'Tuned Hedge regret bound',
  'GameTheoryLib.StrategicGame.isApproxCCE_empirical_iff': 'No-regret empirical CCE characterization',
  'GameTheoryLib.ZeroSumGame.mixedSaddleGap_empirical_eq': 'Empirical zero-sum saddle gap identity',
  'GameTheoryLib.MathlibExtras.iConvexComb_exp_le': 'Hoeffding’s lemma for simplex averages',
  'GameTheoryLib.CongestionGame.isExactPotential_rosenthalPotential': 'Rosenthal potential theorem',
  'GameTheoryLib.TwoPlayerGame.nash_payoff_le_stackelbergValue': 'First-mover value of commitment',
  'GameTheoryLib.TwoPlayerGame.exists_isStackelbergEquilibrium': 'Stackelberg equilibrium existence',
  'GameTheoryLib.ConstrainedGame.isNashEquilibrium_iff_solvesVI': 'Constrained Nash iff VI solution',
  'GameTheoryLib.MathlibExtras.existsUnique_solvesVI': 'Unique variational inequality solution',
  'GameTheoryLib.DynamicGame.canGuarantee_iff_minimaxValue_le': 'Minimax DP characterization',
  'GameTheoryLib.ZeroSumLQGame.WellPosed.posSemidef_riccati': 'Positive semidefiniteness of Riccati matrices',
  'GameTheoryLib.ZeroSumLQGame.WellPosed.riccati_eq_valueMatrix': 'Riccati update equals stage value matrix',
  'GameTheoryLib.ZeroSumLQGame.WellPosed.isFeedbackSaddle': 'Zero-sum LQ Riccati feedback saddle',
  'GameTheoryLib.ZeroSumLQGame.WellPosed.hinf_bound': 'Finite-horizon H∞ disturbance attenuation',
  'GameTheoryLib.Examples.ScalarLQ.canGuarantee_iff': 'Sharp scalar H∞ attenuation threshold',
  'GameTheoryLib.MathlibExtras.isGlobalMin_affine_quadratic_iff': 'Stationarity for affine quadratic minimization',
  'GameTheoryLib.NashLQGame.riccati_last': 'Terminal Riccati matrices',
  'GameTheoryLib.NashLQGame.riccati_castSucc': 'Coupled Riccati recursion',
  'GameTheoryLib.NashLQGame.WellPosed.state': 'Symmetric state weights',
  'GameTheoryLib.NashLQGame.WellPosed.rowWeight': 'Symmetric row effort weights',
  'GameTheoryLib.NashLQGame.WellPosed.colWeight': 'Symmetric column effort weights',
  'GameTheoryLib.NashLQGame.WellPosed.rowPos': 'Strict convexity in the row action',
  'GameTheoryLib.NashLQGame.WellPosed.colPos': 'Strict convexity in the column action',
  'GameTheoryLib.NashLQGame.WellPosed.joint': 'Invertible joint response matrix',
  'GameTheoryLib.NashLQGame.isNashEquilibrium_iff_stationarity': 'Stage Nash iff joint stationarity',
  'GameTheoryLib.NashLQGame.isSymm_riccati': 'Symmetry of coupled Riccati matrices',
  'GameTheoryLib.NashLQGame.responseMatrix_mul_gain': 'Coupled feedback gain equations',
  'GameTheoryLib.NashLQGame.WellPosed.isNashEquilibrium_stageGame_iff': 'Unique Nash actions at each state',
  'GameTheoryLib.NashLQGame.WellPosed.stageNash': 'Stage Nash equilibrium under feedback',
  'GameTheoryLib.NashLQGame.costToGo_last': 'Terminal quadratic costs',
  'GameTheoryLib.NashLQGame.transition_feedback': 'Closed-loop state transition',
  'GameTheoryLib.NashLQGame.stageCost_eq': 'One-step quadratic cost identity',
  'GameTheoryLib.NashLQGame.costToGo_eq': 'Quadratic costs after every history',
  'GameTheoryLib.NashLQGame.WellPosed.le_costToGo': 'Cost bound for unilateral deviations',
  'GameTheoryLib.NashLQGame.WellPosed.isFeedbackNash': 'Coupled Riccati feedback Nash equilibrium',
  'GameTheoryLib.Examples.ScalarLQNash.det_responseMatrix': 'Scalar response determinant',
  'GameTheoryLib.Examples.ScalarLQNash.wellPosed': 'Well-posedness for positive effort prices',
  'GameTheoryLib.Examples.ScalarLQNash.gain_eq': 'Scalar Nash gains',
  'GameTheoryLib.Examples.ScalarLQNash.feedback_eq': 'Scalar Nash controls',
  'GameTheoryLib.Examples.ScalarLQNash.riccati_zero': 'Initial scalar Riccati coefficients',
  'GameTheoryLib.Examples.ScalarLQNash.isFeedbackNash': 'Scalar feedback Nash equilibrium',
  'GameTheoryLib.Examples.ScalarLQNash.cost_le_deviation': 'Scalar cost bound for unilateral deviations',
  'GameTheoryLib.Examples.ScalarLQNash.row_deviation': 'Row player’s deviation bound',
  'GameTheoryLib.Examples.ScalarLQNash.col_deviation': 'Column player’s deviation bound',
  'GameTheoryLib.Examples.ScalarLQNash.asymmetric_gains': 'Gains for unequal effort prices',
  'GameTheoryLib.Examples.ScalarLQNash.asymmetric_costs': 'Costs for unequal effort prices',
  'GameTheoryLib.MathlibExtras.isMinOn_of_coordinatewise': 'From coordinate minima to a joint minimum',
  'GameTheoryLib.StaticTeam.IsTeamOptimal.isPersonByPersonOptimal': 'Team optimality rules out unilateral gains',
  'GameTheoryLib.StaticTeam.isNashEquilibrium_iff_isPersonByPersonOptimal': 'Nash equilibrium of the policy game',
  'GameTheoryLib.StaticTeam.convex_feasible': 'Convex sets of admissible rules',
  'GameTheoryLib.StaticTeam.convexOn_expectedCost': 'Convexity of expected cost',
  'GameTheoryLib.StaticTeam.strictConvexOn_expectedCost': 'Strict convexity with full signal support',
  'GameTheoryLib.StaticTeam.differentiableAt_expectedCost': 'Differentiating the expected cost',
  'GameTheoryLib.Experiment.weights_postprocess': 'Output probabilities after processing',
  'GameTheoryLib.Experiment.postprocess_assoc': 'Associativity of channel composition',
  'GameTheoryLib.Experiment.postprocess_id': 'Copying preserves the signal law',
  'GameTheoryLib.Experiment.deterministic_postprocess': 'Lifting a rule through a decoder',
  'GameTheoryLib.Experiment.isGarblingOf_of_decode': 'A decoder gives a deterministic garbling',
  'GameTheoryLib.Experiment.risk_eq': 'Average loss over signals and actions',
  'GameTheoryLib.Experiment.risk_postprocess': 'Simulating a rule preserves every risk',
  'GameTheoryLib.Experiment.bayesRisk_le_minimaxRisk': 'Bayes risk bounds minimax risk from below',
  'GameTheoryLib.Experiment.IsGarblingOf.refl': 'Every experiment garbles to itself',
  'GameTheoryLib.Experiment.IsGarblingOf.trans': 'Successive garblings compose',
  'GameTheoryLib.Experiment.IsGarblingOf.iInf_le': 'Comparing criteria on risk vectors',
  'GameTheoryLib.Examples.BinarySensor.weights_sensor': 'Probabilities of a correct or flipped bit',
  'GameTheoryLib.Examples.BinarySensor.risk_copy': 'Error when copying the observed bit',
  'GameTheoryLib.Examples.BinarySensor.avgRisk_eq': 'Mean error of a randomized decoder',
  'GameTheoryLib.Examples.BinarySensor.le_crossover': 'A second sensor cannot reduce error',
  'GameTheoryLib.Examples.BinarySensor.lt_crossover': 'When a second flip strictly raises error',
  'GameTheoryLib.Examples.TeamEstimation.estimate_isTeamOptimal': 'Optimal estimates from private bits',
  'GameTheoryLib.Examples.TeamEstimation.expectedCost_estimate': 'Optimal two-bit cost equals seven',
  'GameTheoryLib.Examples.TeamEstimation.binary_isTeamOptimal_iff': 'Unique optimal two-bit estimates',
  'GameTheoryLib.Examples.NonconvexTeam.zero_isPersonByPersonOptimal': 'No agent can improve alone at zero',
  'GameTheoryLib.Examples.NonconvexTeam.not_convexOn_expectedCost': 'Failure of joint convexity',
  'GameTheoryLib.Examples.NonconvexTeam.convexOn_unilateral': 'Convexity in each rule separately',
  'GameTheoryLib.Invariance.isGreatest_safetySet': 'Greatest controlled safety set',
  'GameTheoryLib.Invariance.canMaintainWith_iff_cover': 'Information cover characterization',
}

const landmarkOrder = [
  'GameTheoryLib.ExtensiveGame.exists_isSubgamePerfect',
  'GameTheoryLib.ExtensiveGame.kuhn',
  'GameTheoryLib.ZeroSumGame.mixed_minimax',
  'GameTheoryLib.ZeroSumStochasticGame.exists_stationary_saddle',
  'GameTheoryLib.StaticTeam.isPersonByPersonOptimal_iff_isTeamOptimal',
  'GameTheoryLib.Experiment.IsGarblingOf.riskSet_subset',
  'GameTheoryLib.DynamicGame.canGuarantee_iff_minimaxValue_le',
  'GameTheoryLib.CongestionGame.isExactPotential_rosenthalPotential',
  'GameTheoryLib.ConstrainedGame.isNashEquilibrium_iff_solvesVI',
  'GameTheoryLib.TwoPlayerGame.nash_payoff_le_stackelbergValue',
  'GameTheoryLib.Invariance.isGreatest_safetySet',
]

function humanizeTheoremToken(tok) {
  if (theoremPhraseMap[tok]) return theoremPhraseMap[tok]
  return tok
    .replace(/([a-z0-9])([A-Z])/g, '$1 $2')
    .replace(/([A-Z]+)([A-Z][a-z])/g, '$1 $2')
    .split(/\s+/)
    .map(w => {
      const lower = w.toLowerCase()
      if (properWords[lower]) return properWords[lower]
      return keepCaps.has(w) ? w : lower
    })
    .join(' ')
}

function humanizeTheorem(d) {
  if (d.file.role === 'paper') return d.title
  if (descriptions[d.id]?.[0]) return descriptions[d.id][0]
  if (flagshipTitles[d.id]) return flagshipTitles[d.id]
  const leaf = d.name.split('.').at(-1)
  const parts = leaf.split('_').filter(Boolean).map(humanizeTheoremToken)
  let text = parts.join(' ').replace(/\s+/g, ' ').trim()
  if (text.endsWith(' iff')) text = text.slice(0, -4) + ' characterization'
  else if (text.endsWith(' ≤')) text = text.slice(0, -2) + ' upper bound'
  else if (text.endsWith(' ≥')) text = text.slice(0, -2) + ' lower bound'
  else if (text.endsWith(' =')) text = text.slice(0, -2) + ' identity'
  text = text
    .replace(/([=≠≤≥<>]) zero\b/g, '$1 0')
    .replace(/^existence of (a |an )?/i, 'Existence of ')
    .replace(/^membership in (.+) characterization$/i, (_, s) => `${s} membership`)
    .replace(/\bnon (\w+)/g, 'non-$1')
  return text ? text[0].toUpperCase() + text.slice(1) : leaf
}

function buildArchitecture(data, modules) {
  const meta = {}
  const theoryByPillar = new Map()

  for (const m of modules) {
    const f = m.file
    const { role } = f
    const defs = f.items.filter(d => d.kind !== 'Theorem').length
    const theorems = f.items.filter(d => d.kind === 'Theorem').length
    const subgroup = role === 'theory' ? subgroupOf(f.name, f.pillar) : ''
    const shortLabel = shortModuleLabel(f, role)
    meta[m.id] = {
      name: f.name,
      shortName: f.name.replace(/^GameTheoryLib\./, ''),
      label: m.title,
      shortLabel,
      pillar: f.pillar,
      role,
      subgroup,
      defs,
      theorems,
    }
    if (role === 'theory') {
      if (!theoryByPillar.has(f.pillar)) theoryByPillar.set(f.pillar, [])
      theoryByPillar.get(f.pillar).push(m)
    }
  }

  // Compute cross-pillar theory edges (directed: imported pillar -> importing pillar).
  const crossMap = new Map()
  const pillarParents = new Map([...theoryByPillar.keys()].map(p => [p, new Set()]))
  for (const [pillar, mods] of theoryByPillar) {
    for (const m of mods) {
      for (const dep of m.dependencies) {
        const depMeta = meta[dep.id]
        if (!depMeta || depMeta.role !== 'theory' || depMeta.pillar === pillar) continue
        const key = `${depMeta.pillar}->${pillar}`
        if (!crossMap.has(key)) crossMap.set(key, { from: depMeta.pillar, to: pillar, pairs: [] })
        crossMap.get(key).pairs.push([dep.id, m.id])
        pillarParents.get(pillar).add(depMeta.pillar)
      }
    }
  }

  // Topological layer per theory pillar so foundations sit at Layer 0, core at Layer 1, extensions at Layer 2+.
  const layerMemo = new Map()
  function pillarLayer(p, stack = new Set()) {
    if (layerMemo.has(p)) return layerMemo.get(p)
    if (stack.has(p)) return 0
    stack.add(p)
    const ps = [...(pillarParents.get(p) ?? [])]
    const lvl = ps.length ? 1 + Math.max(...ps.map(q => pillarLayer(q, stack))) : 0
    stack.delete(p)
    layerMemo.set(p, lvl)
    return lvl
  }

  const pillars = [...theoryByPillar.entries()].map(([id, mods]) => {
    const umbrella = data.files.find(f => f.label === id)
    const info = umbrella ?? { title: id, summary: `Lean modules in the ${id} pillar.` }
    const sorted = [...mods].sort(rankOrder)
    const subgroups = [...new Set(sorted.map(m => meta[m.id].subgroup).filter(Boolean))]
    return {
      id,
      title: info.title,
      summary: info.summary,
      layer: pillarLayer(id),
      color: pillarAccents[id] ?? '#4d227a',
      modules: sorted.map(m => m.id),
      subgroups,
      defs: sorted.reduce((n, m) => n + meta[m.id].defs, 0),
      theorems: sorted.reduce((n, m) => n + meta[m.id].theorems, 0),
    }
  }).sort((a, b) => a.layer - b.layer || b.modules.length - a.modules.length || a.title.localeCompare(b.title, 'en'))

  const crossEdges = [...crossMap.values()]
    .sort((a, b) => b.pairs.length - a.pairs.length || a.from.localeCompare(b.from, 'en'))

  return { pillars, crossEdges, meta, accents: pillarAccents }
}

/** The headline results are those that Audit.lean checks. */
export const headlineIds = data => new Set([...data.audit.matchAll(/^#print axioms\s+(\S+)/gm)].map(m => m[1]))

const mostCommon = values => {
  const counts = new Map()
  for (const v of values) counts.set(v, (counts.get(v) ?? 0) + 1)
  return [...counts].sort((a, b) => b[1] - a[1])[0] ?? []
}

/**
 * Gives every declaration outside of the papers a section of the blueprint. A declaration that the
 * blueprint cites has the section of its statement. Any other one goes to the main chapter of its
 * module, next to the closest cited declaration, first below it and then above it. The modules that
 * the blueprint never cites are the sections of a last chapter.
 */
function placeDeclarations(data, arch) {
  const outline = readOutline()
  const chapters = outline.chapters.map(c => ({ ...c, sections: [...c.sections] }))
  const other = { id: 'other', num: '', title: 'Not in the blueprint', sections: [] }
  const sectionOf = new Map()
  for (const file of data.files) {
    if (file.role === 'paper') continue
    const cited = d => outline.places.get(d.id)
    const [main] = mostCommon(file.items.map(d => cited(d)?.chapter).filter(Boolean))
    if (!main && file.items.some(d => d.kind === 'Theorem')) {
      const m = arch.meta['module-' + file.name]
      other.sections.push({ id: 'other_s_' + (other.sections.length + 1), num: '', title: m.subgroup ? `${m.subgroup} · ${m.shortLabel}` : m.shortLabel })
    }
    file.items.forEach((d, i) => {
      const near = cited(d) ? d : [...file.items.slice(i), ...file.items.slice(0, i).reverse()].find(e => main && cited(e)?.chapter === main)
      const section = near ? cited(near).section : main ? '' : other.sections.at(-1)?.id
      if (section) sectionOf.set(d.id, section)
    })
  }
  if (other.sections.length) chapters.push(other)
  return { chapters, sectionOf, places: outline.places }
}

function buildProofModel(data, proofs, arch) {
  const headlineSet = headlineIds(data)
  const meta = {}
  const { chapters: outline, sectionOf, places } = placeDeclarations(data, arch)
  const bySection = new Map()

  for (const d of proofs) {
    const modId = 'module-' + d.file.name
    const modMeta = arch.meta[modId]
    const headline = headlineSet.has(d.id)
    meta[d.id] = {
      title: humanizeTheorem(d),
      leanName: d.name,
      moduleId: modId,
      moduleLabel: modMeta?.shortLabel ?? d.file.label,
      subgroup: modMeta?.subgroup ?? '',
      pillar: d.file.pillar,
      headline,
      reference: d.reference ?? '',
      axiomsOk: (d.unexpected?.length ?? 0) === 0,
      section: sectionOf.get(d.id) ?? '',
    }
    if (modMeta.role === 'paper') continue
    const section = sectionOf.get(d.id)
    if (!bySection.has(section)) bySection.set(section, [])
    bySection.get(section).push(d)
  }

  // The first results to show: landmarks, then those with a chosen title, then the most connected ones
  const known = d => landmarkOrder.includes(d.id) ? 2 : Number(Boolean(flagshipTitles[d.id] || descriptions[d.id]))
  const feature = items => {
    const headlines = items.filter(d => meta[d.id].headline)
    return [...(headlines.length ? headlines : items)]
      .sort((a, b) => (known(b) - known(a))
        || (b.dependencies.length + b.usedBy.length) - (a.dependencies.length + a.usedBy.length))
      .slice(0, 4)
      .map(d => d.id)
  }
  const chapters = outline.map(chapter => {
    const sections = chapter.sections.map(section => {
      const items = [...(bySection.get(section.id) ?? [])].sort(rankOrder)
      const modules = new Map()
      for (const d of items) {
        const id = 'module-' + d.file.name
        const { shortLabel, subgroup } = arch.meta[id]
        if (!modules.has(id)) modules.set(id, { id, label: shortLabel, subgroup, total: 0 })
        modules.get(id).total++
      }
      return {
        ...section,
        total: items.length,
        headlineCount: items.filter(d => meta[d.id].headline).length,
        modules: [...modules.values()],
        theorems: items.map(d => d.id),
      }
    }).filter(section => section.total)
    const items = sections.flatMap(section => section.theorems.map(id => data.byId.get(id)))
    const [pillar] = mostCommon(items.filter(d => d.file.role === 'theory').map(d => d.file.pillar))
    return {
      id: chapter.id,
      num: chapter.num,
      title: chapter.title,
      color: chapter.num ? pillarAccents[pillar] ?? '#4d227a' : '#6c657a',
      total: items.length,
      headlineCount: items.filter(d => meta[d.id].headline).length,
      featured: feature(items),
      sections,
      uses: mainLinks(data, sections.map(s => s.id), id => sectionOf.get(id)),
    }
  }).filter(chapter => chapter.total)

  const chapterOf = new Map(outline.flatMap(c => c.sections.map(s => [s.id, c.id])))
  const uses = mainLinks(data, chapters.map(c => c.id), id => chapterOf.get(sectionOf.get(id)))

  // The statement of the blueprint for each Lean name, theorem or not
  const statements = {}
  for (const d of data.items) if (places.has(d.id)) statements[d.id] = places.get(d.id).label

  // Where to find the theorems of a module: the section with most of them
  const moduleSections = {}
  for (const file of data.files) {
    const [section] = mostCommon(file.items.filter(d => d.kind === 'Theorem').map(d => sectionOf.get(d.id)).filter(Boolean))
    if (section) moduleSections['module-' + file.name] = section
  }

  for (const id of Object.keys(flagshipTitles)) {
    if (!meta[id]) throw new Error('Outdated flagshipTitles entry in dependencies.mjs: ' + id)
  }
  for (const id of landmarkOrder) {
    if (!meta[id]) throw new Error('Outdated landmarkOrder entry in dependencies.mjs: ' + id)
  }
  const landmarks = [...landmarkOrder]

  return { chapters, uses, landmarks, meta, statements, moduleSections }
}

/**
 * The main links between groups of declarations (chapters, or the sections of one), as [from, to, uses].
 * A link is a main one if it has at least a tenth of what `to` uses from the other groups. The result has
 * no cycle: where groups use each other in a circle, the weakest links are left out.
 */
function mainLinks(data, order, groupOf) {
  const counts = new Map(order.map(id => [id, new Map()]))
  for (const d of data.items) {
    const to = groupOf(d.id)
    if (!counts.has(to)) continue
    for (const dep of d.dependencies) {
      const from = groupOf(dep.id)
      if (from !== to && counts.has(from)) counts.get(from).set(to, (counts.get(from).get(to) ?? 0) + 1)
    }
  }
  const all = order.flatMap(from => [...counts.get(from)].map(([to, n]) => [from, to, n]))
  const total = new Map(order.map(id => [id, all.reduce((sum, [, to, n]) => sum + (to === id ? n : 0), 0)]))
  // Take the strongest links first, and skip those that would close a cycle.
  const links = all.filter(([, to, n]) => n >= total.get(to) / 10).sort((a, b) => b[2] - a[2])
  const next = new Map(order.map(id => [id, []]))
  const reaches = (from, to) => from === to || next.get(from).some(id => reaches(id, to))
  return links.filter(([from, to]) => {
    if (reaches(to, from)) return false
    next.get(from).push(to)
    return true
  })
}

/** The proof view for each pillar: its main chapter, or every chapter if the pillar is spread over many. */
function pillarChapters(data, proofModel) {
  const chapterOf = new Map(proofModel.chapters.flatMap(c => c.sections.flatMap(s => s.theorems.map(id => [id, c.id]))))
  return Object.fromEntries(data.pillars.map(pillar => {
    const owned = data.theorems.filter(d => d.file.pillar === pillar && chapterOf.has(d.id))
    const [chapter, n] = mostCommon(owned.map(d => chapterOf.get(d.id)))
    return ['pillar-' + pillar, chapter && n >= owned.length * 0.4 ? 'chapter=' + chapter : 'proofs']
  }))
}

function buildGraphModel(data) {
  const proofs = data.items.filter(d => d.kind === 'Theorem')
  const modules = data.files.map(file => ({
    id: 'module-' + file.name,
    name: file.name,
    title: file.label,
    order: file.order,
    file: { ...file, label: 'Module' },
    summary: file.summary ?? 'Module in GameTheoryLib.',
    kind: 'Module',
  }))
  for (const m of modules) {
    m.dependencies = modules.filter(f => m.file.imports.includes(f.name))
    m.usedBy = modules.filter(f => f.file.imports.includes(m.name))
  }
  const arch = buildArchitecture(data, modules)
  const proofModel = buildProofModel(data, proofs, arch)
  return { modules, arch, proofModel }
}

/** Compact JSON payload for the module architecture explorer, proof workbench, and inspector. */
export function graphData(data) {
  const { modules, arch, proofModel } = buildGraphModel(data)
  const pillars = pillarChapters(data, proofModel)
  const nodes = {}
  for (const d of data.items) {
    const humanTitle = proofModel.meta[d.id]?.title ?? d.title
    nodes[d.id] = [
      d.kind,
      humanTitle,
      d.summary,
      page(d),
      source(d.file, d.line),
      d.dependencies.map(p => p.id),
      d.usedBy.map(u => u.id),
    ]
  }
  for (const m of modules) {
    nodes[m.id] = [
      'Module',
      m.title,
      m.summary,
      modulePage(m.file),
      source(m.file),
      m.dependencies.map(p => p.id),
      m.usedBy.map(u => u.id),
    ]
  }
  const groups = data.chapters.map(m => [m.label, m.items.map(d => d.id)])
  return { pillars, nodes, groups, arch, proofs: proofModel }
}

export function dependencies(data) {
  const title = 'Dependency graph'
  const intro = 'Interactive module architecture and theorem proof explorer for GameTheoryLib.'
  const fallback = `<ul class="refs">${data.chapters.map(m =>
    `<li><a href="${modulePage(m)}">${esc(m.label)}</a></li>`).join('')}</ul>`

  return layout(data, 'dependencies', title, intro, `<section class="graph-bar" aria-label="Graph tools">
    <div class="graph-bar-left">
      <h1 class="sr-only">Dependency graph</h1>
      <div class="switch"><a href="#modules">Modules</a><a href="#proofs">Proofs</a></div>
      <select aria-label="Focus declaration" id="focus">
        <option value="modules">Find a declaration…</option>
      </select>
    </div>
    <div class="graph-bar-right">
      <div class="zoom-tools" aria-label="Graph zoom controls">
        <button type="button" id="zoom-out" aria-label="Zoom out" title="Zoom out">−</button>
        <button type="button" id="zoom-fit" title="Fit graph to view">Fit</button>
        <button type="button" id="zoom-in" aria-label="Zoom in" title="Zoom in">+</button>
      </div>
    </div>
  </section>
  <main id="main" class="graph-stage">
    <div class="map-area">
      <div class="map">
        <div data-view="modules" class="arch-view" hidden></div>
        <div data-view="proofs" class="proofs-shell" hidden></div>
      </div>
      <aside class="inspector" aria-live="polite" hidden></aside>
    </div>
    <noscript>${fallback}</noscript>
  </main>`, ['graph-data', 'graph'], { path: 'dependencies.html', canvas: true })
}
