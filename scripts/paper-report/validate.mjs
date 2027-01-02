/**
 * Strict, human-readable validation for `paper.json` manifests.
 * Catches typos in status/kind enums, broken dependency edges, and bad `resultId` links
 * before rendering.
 */

export const VALID_STATUSES = new Set(['proved', 'fixed', 'counterexample', 'out_of_scope'])
export const VALID_KINDS = new Set([
  'definition', 'def', 'structure', 'assumption', 'type',
  'theorem', 'lemma', 'proposition', 'corollary', 'remark', 'example',
])
export const VALID_FINDING_KINDS = new Set(['counterexample', 'fixed', 'strengthening', 'omitted_case'])

/** Canonical result node ID shared by `validate.mjs`, `graph.mjs`, and `references.mjs`. */
export function resolveResultId(r) {
  if (!r || typeof r !== 'object') return ''
  if (typeof r.id === 'string' && r.id.trim()) return r.id
  if (typeof r.leanDecl === 'string' && r.leanDecl.trim()) return r.leanDecl
  if (typeof r.label === 'string' && r.label.trim()) return r.label.toLowerCase().replace(/[^a-z0-9]+/g, '_')
  return ''
}

/** Return an array of error messages (`[]` when valid). */
export function validateManifest(manifest) {
  const errors = []
  if (!manifest || typeof manifest !== 'object' || Array.isArray(manifest)) {
    return ['Manifest must be a JSON object.']
  }

  if (!Array.isArray(manifest.results) || manifest.results.length === 0) {
    errors.push('Manifest must contain a non-empty `results` array.')
  } else {
    const ids = new Set()
    const leanIds = new Set()
    for (let i = 0; i < manifest.results.length; i++) {
      const r = manifest.results[i]
      const loc = `results[${i}]`
      if (!r || typeof r !== 'object') {
        errors.push(`${loc} must be an object.`)
        continue
      }
      if (!r.label || typeof r.label !== 'string' || !r.label.trim()) {
        errors.push(`${loc}.label must be a non-empty string.`)
      }
      if (r.id !== undefined && (typeof r.id !== 'string' || !r.id.trim())) {
        errors.push(`${loc}.id must be a non-empty string when provided.`)
      }
      const derivedId = resolveResultId(r)
      if (derivedId) {
        if (ids.has(derivedId)) errors.push(`Duplicate result id "${derivedId}" at ${loc}.`)
        else ids.add(derivedId)
      }
      if (typeof r.leanDecl === 'string' && r.leanDecl.trim()) leanIds.add(r.leanDecl)
      if (!VALID_STATUSES.has(r.status)) {
        errors.push(`${loc}.status "${r.status}" is invalid (expected one of: ${[...VALID_STATUSES].join(', ')}).`)
      }
      if (r.kind !== undefined && !VALID_KINDS.has(String(r.kind).toLowerCase())) {
        errors.push(`${loc}.kind "${r.kind}" is invalid (expected definition/theorem/lemma/etc.).`)
      }
      if (r.uses !== undefined && (!Array.isArray(r.uses) || !r.uses.every(u => typeof u === 'string'))) {
        errors.push(`${loc}.uses must be an array of result IDs.`)
      }
      if (r.dependsOn !== undefined && (!Array.isArray(r.dependsOn) || !r.dependsOn.every(u => typeof u === 'string'))) {
        errors.push(`${loc}.dependsOn must be an array of result IDs.`)
      }
      if (r.usesLibrary !== undefined && (!Array.isArray(r.usesLibrary) || !r.usesLibrary.every(u => typeof u === 'string' && u.trim()))) {
        errors.push(`${loc}.usesLibrary must be an array of non-empty library declaration strings.`)
      }
    }

    for (let i = 0; i < manifest.results.length; i++) {
      const r = manifest.results[i]
      if (!r || typeof r !== 'object') continue
      const deps = [
        ...(Array.isArray(r.uses) ? r.uses : []),
        ...(Array.isArray(r.dependsOn) ? r.dependsOn : []),
      ]
      for (const dep of deps) {
        if (typeof dep !== 'string') continue
        if (!ids.has(dep) && !leanIds.has(dep)) {
          errors.push(`results[${i}] ("${resolveResultId(r) || r.label}") references unknown dependency "${dep}" in \`uses\`/\`dependsOn\` (use \`usesLibrary\` for foundation library nodes).`)
        }
      }
    }

    const findings = manifest.errata ?? manifest.findings ?? []
    if (!Array.isArray(findings)) {
      errors.push('`errata` (or `findings`) must be an array.')
    } else {
      for (let i = 0; i < findings.length; i++) {
        const f = findings[i]
        const loc = `findings[${i}]`
        if (!f || typeof f !== 'object') {
          errors.push(`${loc} must be an object.`)
          continue
        }
        if (f.kind !== undefined && !VALID_FINDING_KINDS.has(f.kind)) {
          errors.push(`${loc}.kind "${f.kind}" is invalid (expected one of: ${[...VALID_FINDING_KINDS].join(', ')}).`)
        }
        if (f.resultId && !ids.has(f.resultId)) {
          errors.push(`${loc}.resultId "${f.resultId}" does not match any entry in \`results\`.`)
        }
      }
    }
  }

  return errors
}

/** Throw a formatted Error if `manifest` fails validation. */
export function assertValidManifest(manifest) {
  const errors = validateManifest(manifest)
  if (errors.length) {
    throw new Error('Invalid paper.json manifest:\n  - ' + errors.join('\n  - '))
  }
}
