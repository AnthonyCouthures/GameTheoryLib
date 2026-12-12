## Change

<!-- What does this change and why? For a theorem, state its assumptions, textbook/paper reference, and how to use it. -->

## Checklist

- [ ] `node check.mjs` passes locally (Lean build, `-EhasSorry`, axiom audit, consumer test, catalog freshness, website tests)
- [ ] New public declarations include clear Lean docstrings (`/-- ... -/`)
- [ ] `website/catalog.json` refreshed with `node website/build.mjs --refresh` (if Lean sources changed)
- [ ] Headline theorems listed in `Audit.lean` (and any axiom changes explained below)

## Verification

<!-- Which checks ran? Mention any skipped checks, changed axiom reports, or UI checks. -->
