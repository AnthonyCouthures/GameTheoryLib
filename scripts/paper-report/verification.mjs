/** These are the only axioms allowed by GameTheoryLib's Audit.lean. */
export const STANDARD_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound'])

// Only the catalog adapter sets this marker. An inspection JSON file cannot supply it.
const fromCatalog = Symbol('fromCatalog')

/** Project the already fingerprint-checked website catalog onto the inspector format.
 * The paper graph retains its curated edges. Catalog 'uses' has different semantics. */
export function catalogInspection({ items }) {
  const declarations = items.map(({ id, kind, file, line, axioms, statement }) =>
    ({ id, kind, module: file.name, line, axioms, statement }))
  return { [fromCatalog]: true, declarations }
}

function strings(xs) {
  return Array.isArray(xs) && xs.every(x => typeof x === 'string' && x.trim())
}

/**
 * The statement that Lean printed, without the noise of its first line: the short name, no list of
 * universes, and `Type*` for a universe that Lean named itself and only one variable uses.
 */
export function readableStatement({ id, kind, statement }) {
  if (!statement) return null
  const text = statement.replace(id, () => id.split('.').at(-1)).replace(/^(\S+?)\.\{[^}]*\}/, '$1')
  const uses = universe => text.split(new RegExp('\\b' + universe + '\\b')).length - 1
  const keyword = { Definition: 'def', Type: 'structure' }[kind] ?? String(kind ?? '').toLowerCase()
  return (keyword + ' ' + text).replace(/([({][^(){}: ]+ : [^(){}]*)\b(Type|Sort) (u_\d+)(?=[)}])/g,
    (all, before, sort, universe) => uses(universe) === 1 ? before + sort + '*' : all)
}

/** Index only machine evidence. An absent axiom list and an inspected [] differ. */
export function indexInspection(inspect) {
  const declarations = inspect?.declarations ?? []
  if (!Array.isArray(declarations) ||
      (inspect?.declarationCount != null && inspect.declarationCount !== declarations.length)) {
    throw new Error('Invalid inspection declaration count')
  }
  const byId = new Map()
  const unexpected = new Set()
  function record(xs, prefix = '') {
    if (xs === undefined) return
    if (!strings(xs)) throw new Error('Invalid unexpectedAxioms in inspection')
    for (const x of xs) unexpected.add(prefix + x)
  }
  record(inspect?.unexpectedAxioms)
  for (const d of declarations) {
    if (!d || typeof d.id !== 'string' || !d.id.trim() || byId.has(d.id)) {
      throw new Error('Missing or duplicate inspected declaration: ' + d?.id)
    }
    // Recompute even if the inspector supplied an empty unexpectedAxioms list.
    if (d.axioms != null && !strings(d.axioms)) throw new Error('Invalid axiom list for ' + d.id)
    const axioms = d.axioms ?? null
    const extra = axioms?.filter(a => !STANDARD_AXIOMS.has(a)) ?? []
    record(extra, d.id + ': ')
    record(d.unexpectedAxioms, d.id + ': ')
    byId.set(d.id, {
      ...d, axioms, unexpectedAxioms: [...new Set([...extra, ...(d.unexpectedAxioms ?? [])])],
    })
  }
  return { byId, unexpectedAxioms: [...unexpected] }
}

/** A paper's editorial status never supplies evidence for the axiom check. */
export function declarationAudit(d) {
  const axioms = d?.axioms ?? null
  const unexpectedAxioms = d?.unexpectedAxioms ?? []
  const verification = unexpectedAxioms.length ? 'Failed' : axioms === null ? 'Unverified' : 'Verified'
  return { axioms, unexpectedAxioms, verification }
}

/** A paper inspection may omit library nodes. Only paper results count towards coverage. */
export function modalAudit({ isLibrary, verification, axioms, unexpectedAxioms }) {
  let axiomLabel = isLibrary && verification === 'Unverified' ? 'No separate evidence' : verification
  if (axioms !== null) axiomLabel += ' [' + axioms.join(', ') + ']'
  if (unexpectedAxioms.length) axiomLabel += ' · unexpected axioms [' + unexpectedAxioms.join(', ') + ']'
  return { verification, axioms, unexpectedAxioms, axiomLabel }
}

/** Count in-scope results, including those without a Lean name. Zero is never a pass. */
export function reportAudit(nodes, inspect, unexpectedAxioms) {
  const results = nodes.filter(n => !n.isLibrary && n.status !== 'out_of_scope')
  const missing = results.filter(n => n.axioms === null).map(n => n.leanDecl || n.id)
  const total = results.length
  const checked = total - missing.length
  const source = !inspect ? 'No inspection supplied'
    : inspect[fromCatalog] ? 'website/catalog.json' : 'InspectPaper.lean'
  let status, detail
  if (unexpectedAxioms.length) {
    status = 'Failed'
    detail = 'unexpected axioms detected'
  } else if (!total || missing.length) {
    status = 'Unverified'
    detail = total ? 'missing axiom evidence' : 'no in-scope results'
  } else {
    status = 'Verified'
    detail = 'only standard axioms'
  }
  const summary = `${status} · ${checked}/${total} results checked · ${detail}`
  return { status, source, checked, total, missing, summary }
}

/**
 * Machine-check `manifest.provenance.nonVacuityWitness.leanDecl` against the compiled inspection.
 * Returns null when no witness is declared in the manifest.
 */
export function verifyWitness(manifest, declMap, trackedLeanIds) {
  const decl = manifest?.provenance?.nonVacuityWitness?.leanDecl
  if (!decl) return null
  if (!declMap || declMap.size === 0) {
    return { status: 'Unverified', decl, axioms: null, referencesResult: false, detail: 'no inspection supplied' }
  }
  const d = declMap.get(decl)
  if (!d) {
    return { status: 'Missing', decl, axioms: null, referencesResult: false, detail: 'declaration not found in inspect.json' }
  }
  const audit = declarationAudit(d)
  const usesLocal = Array.isArray(d.usesLocal) ? d.usesLocal : []
  const referencesResult = usesLocal.some(u => trackedLeanIds.has(u))
  if (audit.verification === 'Failed') {
    return {
      status: 'Failed',
      decl,
      axioms: audit.axioms,
      unexpectedAxioms: audit.unexpectedAxioms,
      referencesResult,
      detail: 'unexpected axioms: ' + audit.unexpectedAxioms.join(', '),
    }
  }
  if (audit.verification === 'Unverified') {
    return { status: 'Unverified', decl, axioms: null, referencesResult, detail: 'missing axiom list' }
  }
  return {
    status: 'Verified',
    decl,
    axioms: audit.axioms,
    unexpectedAxioms: [],
    referencesResult,
    detail: referencesResult ? 'compiled · standard axioms · applies paper result' : 'compiled · standard axioms',
  }
}
