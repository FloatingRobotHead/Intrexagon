# Verification of this package

All 37 packaged Lean files compile together with Lean 4.36.0, including the
universal theorem and all six corollary endpoints. The main theorem's proof
bodies remain unchanged. The corollaries use the universal six-point certificate;
the old knot-complement argument is absent from this source tree.

`validation/corollary-build.json` records the compiled Lean source hashes and
the seven public endpoints. The pinned Palomar workflow records the independent
checks for the exact commit. Its full result must be checked before submission.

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

For independent statement comparison and kernel replay, run `lake comparator`.
It builds and exports the Challenge and Solution with the required primitive
kernel declarations, checks all seven statements and the axiom allowlist, and
replays the solution in Lean's kernel. Additional checkers can be configured via
`external_kernels` in a copy of `comparator.json`, including
`["con-leche", "--verified", "--jobs=2"]` and
`["con-ron", "--verified", "--jobs=2"]`.
