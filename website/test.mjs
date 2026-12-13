import { built, docGenOut, hasBuiltDocs } from './build.mjs'
import test from 'node:test'
import assert from 'node:assert/strict'
import { existsSync, readFileSync } from 'node:fs'
import { catalog, root, searchIndex } from './lib/catalog.mjs'
import { graphData } from './lib/dependencies.mjs'
import { modulePage, page, source } from './lib/html.mjs'

const data = catalog()
const dist = root + 'website/dist/'
const read = file => readFileSync(dist + file, 'utf8')
const gData = graphData(data)
const sIndex = searchIndex(data)

function validDocHref(url) {
  const [path, fragment] = url.split('#')
  if (path === 'docs/index.html') return true
  const validMods = new Set(data.files.map(f => modulePage(f)))
  if (!validMods.has(path)) return false
  if (fragment && !data.byId.has(decodeURIComponent(fragment))) return false
  return true
}

test('each local page, script, image and fragment resolves', () => {
  const pages = new Map([...built].filter(f => f.endsWith('.html')).map(f => [f, read(f)]))
  const docCache = new Map()
  const readDoc = rel => {
    if (!docCache.has(rel)) docCache.set(rel, readFileSync(docGenOut + rel, 'utf8'))
    return docCache.get(rel)
  }

  for (const [file, html] of pages) {
    assert.match(html, /<h1(?: |>)/, file)
    for (const [, url] of html.matchAll(/(?:href|src)="([^"]+)"/g)) {
      if (url.startsWith('https://')) continue
      if (file === 'docs/index.html') {
        if (url.startsWith('../')) {
          const up = url.slice(3).split('#')[0]
          assert.ok(built.has(up), file + ' → ' + url)
          continue
        }
        if (url === 'index.html') continue
      }
      const [path, fragment] = url.split('#')
      const target = path || file
      if (path.startsWith('docs/')) {
        assert.ok(validDocHref(url), file + ' → ' + url)
        if (hasBuiltDocs) {
          const rel = path.slice(5)
          assert.ok(existsSync(docGenOut + rel), `Missing doc-gen4 page ${rel} referenced from ${file}`)
          if (fragment) {
            const decoded = decodeURIComponent(fragment)
            assert.ok(readDoc(rel).includes(`id="${decoded}"`), `Missing doc-gen4 anchor #${decoded} in ${rel}`)
          }
        }
        continue
      }
      assert.ok(built.has(target), file + ' → ' + url)
      if (fragment) {
        const dest = pages.get(target)
        const decoded = decodeURIComponent(fragment)
        const inGraph = target === 'dependencies.html' && (
          decoded === 'proofs' || decoded === 'modules' || Boolean(gData.pillars[decoded]) || Boolean(gData.nodes[decoded])
        )
        assert.ok(dest.includes(`id="${decoded}"`) || inGraph, file + ' → ' + url)
      }
    }
  }
})

test('all declarations have doc-backed summaries, valid source lines, and doc-gen4 links', () => {
  assert.equal(data.byId.size, data.items.length)
  assert.equal(data.byId.get('Lean4Games.DynamicGame.instFiniteHistory').kind, 'Instance')

  const docCache = new Map()
  const readDoc = rel => {
    if (!docCache.has(rel)) docCache.set(rel, readFileSync(docGenOut + rel, 'utf8'))
    return docCache.get(rel)
  }

  for (const d of data.items) {
    const lines = d.file.source.split('\n')
    assert.ok(lines[d.line - 1].includes(d.name) || d.kind === 'Instance', d.id)
    assert.ok(d.summary.length > 0, d.id)
    if (d.doc.includes('Reference:')) {
      assert.ok(d.reference, 'Expected parsed reference: ' + d.id)
    }
    assert.ok(gData.nodes[d.id], 'Missing graph-data node: ' + d.id)
    assert.equal(gData.nodes[d.id][3], page(d))
    assert.equal(gData.nodes[d.id][4], source(d.file, d.line))
    if (hasBuiltDocs) {
      const rel = modulePage(d.file).slice(5)
      assert.ok(existsSync(docGenOut + rel), `Missing doc-gen4 file for module ${d.file.name}`)
      assert.ok(readDoc(rel).includes(`id="${d.id}"`), `Missing doc-gen4 anchor for ${d.id} in ${rel}`)
    }
  }

  for (const [, , , url] of sIndex) {
    assert.ok(validDocHref(url), 'Invalid search-index doc link: ' + url)
  }

  const examplesHtml = read('examples.html')
  for (const m of data.chapters.filter(c => c.pillar === 'Examples')) {
    assert.ok(examplesHtml.includes(modulePage(m)), 'Missing example doc link on examples.html: ' + m.name)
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

test('core game models, zero-sum bridge and dominance proofs are cataloged and linked', () => {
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
    }
  }
  const proof = data.byId.get('Lean4Games.StrategicGame.IsNashEquilibrium.survives')
  assert.ok(proof.uses.includes('Lean4Games.StrategicGame.bestReply_survives_succ'))
  assert.ok(data.byId.get('Lean4Games.StrategicGame.isNashEquilibrium_eq_of_dominanceSolvable').uses.includes(proof.id))
})

test('dependency graph preserves proof paths, stays compact, and provides pillar and module views', () => {
  const html = read('dependencies.html')
  // Inspector panels are rendered dynamically from graph-data.js rather than stamped into hidden HTML.
  assert.ok(!html.includes('data-detail='), 'dependencies.html should not embed hidden inspector sections')
  assert.ok(html.length < 400_000, `dependencies.html grew unexpectedly large (${html.length} bytes)`)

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

  // Every local module appears in the module graph and preserves its local-import closure.
  const localModules = new Set(data.files.map(f => f.name))
  const byModId = new Map(data.files.map(f => ['module-' + f.name, f]))
  const leanMod = id => byModId.get(id).imports.filter(name => localModules.has(name)).map(name => 'module-' + name)
  for (const f of data.files) {
    const id = 'module-' + f.name
    assert.ok(modEdges.has(id), 'Missing module node: ' + id)
    assert.ok(gData.nodes[id], 'Missing graph-data module node: ' + id)
    assert.deepEqual(trace(id, m => modEdges.get(m)), trace(id, leanMod), id)
    assert.ok(modEdges.get(id).every(dep => leanMod(id).includes(dep)), id)
  }

  // Every pillar view includes all theorems owned by that pillar and preserves local paths.
  for (const pillar of data.pillars) {
    const viewRe = new RegExp(`<div data-view="pillar-${pillar}" hidden>([\\s\\S]*?)<\\/div>\\s*<div data-view="`)
    const pillarBlock = html.match(viewRe)?.[1]
    assert.ok(pillarBlock, 'Missing pillar graph block: ' + pillar)
    const pEdges = parseEdges(pillarBlock)
    const owned = data.theorems.filter(d => d.file.pillar === pillar)
    for (const d of owned) {
      assert.ok(pEdges.has(d.id), `Pillar ${pillar} missing theorem ${d.id}`)
      const lean = id => data.byId.get(id).dependencies.map(p => p.id).filter(p => pEdges.has(p))
      assert.deepEqual(trace(d.id, id => pEdges.get(id)), trace(d.id, lean), `${pillar}: ${d.id}`)
      assert.ok(pEdges.get(d.id).every(id => lean(d.id).includes(id)), `${pillar}: ${d.id}`)
    }
  }

  // Representative cross-module landmark proof chains remain connected.
  const landmarkChains = [
    ['Lean4Games.Examples.MatchingPennies.no_pure_saddle', 'Lean4Games.ZeroSumGame.lowerValue_eq_upperValue_iff'],
    ['Lean4Games.ZeroSumGame.mixed_minimax', 'Lean4Games.ZeroSumGame.exists_isSaddlePointOn'],
    ['Lean4Games.Examples.TwoRoute.isNashEquilibrium_iff', 'Lean4Games.CongestionGame.isExactPotential_rosenthalPotential'],
    ['Lean4Games.TwoPlayerGame.nash_payoff_le_stackelbergValue', 'Lean4Games.TwoPlayerGame.exists_isStackelbergEquilibrium'],
    ['Lean4Games.Examples.CoupledQuadratic.isNashEquilibrium_iff', 'Lean4Games.ConstrainedGame.isNashEquilibrium_iff_solvesVI'],
    ['Lean4Games.DynamicGame.Refinement.canGuarantee', 'Lean4Games.DynamicGame.Refinement.jointAction_lift'],
    ['Lean4Games.DynamicGame.canGuarantee_iff_minimaxValue_le', 'Lean4Games.DynamicGame.costToGo_le_of_control'],
    ['Lean4Games.Examples.BackupPower.feedback_nash', 'Lean4Games.DynamicGame.isFeedbackNash_of_stageNash'],
    ['Lean4Games.DynamicGame.isGreatest_safetySet', 'Lean4Games.DynamicGame.safetySet_stabilizes'],
    ['Lean4Games.Examples.SignInvariance.one_message_fails', 'Lean4Games.DynamicGame.canMaintainWith_iff_cover'],
  ]
  for (const [result, prereq] of landmarkChains) {
    assert.ok(trace(result, id => edges.get(id)).has(prereq), `${result} should depend on ${prereq}`)
  }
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
