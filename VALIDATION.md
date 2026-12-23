# Verification of this package

The original 31 packaged Lean files compiled successfully with Lean 4.36.0
during preparation. The corollary modules and seven-claim comparator require
a commit-specific mechanical check before submission. `validation/local-build.json` records the source and dependency
hashes, compilation times and log hashes. The standalone Solution axiom audit
is retained in `validation/axioms.txt` and lists only the three permitted
standard axioms. Source preservation and metadata-schema checks passed.

This package selects the full theorem and six corollary endpoints in
`comparator.json`. `Challenge.lean` has seven intentional proof holes and
imports only Mathlib. `Solution.lean` applies the full theorem and its
corollaries, with no tameness hypothesis.

The original main-theorem migration preserves its baseline proof and definition bodies. Visibility
changes are recorded in `provenance/compatibility-edits.json`; the preservation
check reverses those modifiers and compares each section byte-for-byte.
`provenance/module-migration.json` records the source commit, output modules,
line counts and body hashes. Every submitted Lean file uses `module` and is
below 10,000 lines. The standalone Challenge is below 300 lines and 32 KiB.

To rebuild every source with bounded concurrency:

```sh
lake env python3 scripts/rebuild.py --jobs 2
```

This writes source and dependency hashes, timings and diagnostics under
`.lake/palomar-check`. The driver checks all packaged source, not only the
selected endpoint. Standard project builds use `lake build`.

The `Palomar mechanical preflight` GitHub Actions workflow invokes Palomar's
complete protected verifier in `full` mode at a pinned pipeline commit.
Consult its result for the exact submitted source commit. A local build is
not a substitute for that workflow, and a workflow pass is not an editorial
decision or registration. This document does not predeclare a pending run's
outcome. No independent human referee report is asserted.

Toolchain: Lean 4.36.0. Mathlib is pinned by the committed manifest to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The only permitted axioms are
`propext`, `Quot.sound`, and `Classical.choice`.
