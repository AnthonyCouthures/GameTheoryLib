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
      const derivedId = r.id || r.leanDecl || (typeof r.label === 'string' ? r.label.toLowerCase().replace(/[^a-z0-9]+/g, '_') : '')
      if (r.id !== undefined && (typeof r.id !== 'string' || !r.id.trim())) {
        errors.push(`${loc}.id must be a non-empty string when provided.`)
      } else if (derivedId) {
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
    }

    const libIds = new Set(
      (Array.isArray(manifest.libraryNodes) ? manifest.libraryNodes : [])
        .map(n => (typeof n === 'string' ? n : n?.id))
        .filter(Boolean)
        .flatMap(id => [id, `lib:${id}`])
    )
    for (let i = 0; i < manifest.results.length; i++) {
      const r = manifest.results[i]
      for (const dep of [...(r?.uses ?? []), ...(r?.dependsOn ?? [])]) {
        if (!ids.has(dep) && !leanIds.has(dep) && !libIds.has(dep)) {
          errors.push(`results[${i}] ("${r.id || r.label}") references unknown dependency "${dep}" in \`uses\`/\`dependsOn\`.`)
        }
      }
    }

    const findings = manifest.findings ?? manifest.errata ?? []
    if (!Array.isArray(findings)) {
      errors.push('`findings` (or `errata`) must be an array.')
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
