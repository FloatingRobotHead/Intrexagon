# Verification of this package

The package combines the all-knots Intrexagon theorem with six selected independent
corollaries. `comparator.json` selects seven endpoints. `Challenge.lean` imports
only Mathlib and has seven intentional proof holes; `Solution.lean` supplies the
seven proofs with no tameness hypothesis.

The forty independent proof modules import only Mathlib and each other.
`Intrexagon/Consequences/Bridge.lean` supplies their theorem premise using
`Tame.universal_intrexagon`. The compiled dependency audit checks the independent
library separately, including opaque theorem bodies, for placeholders, local
axioms, unsafe declarations, and references to the main proof or its certificate.

`provenance/eight-corollaries.json` records the source archive, source hashes,
module-system port, and visibility edits. The definitions and proof bodies are
preserved. `scripts/check_package.py` checks the ported hashes and the original
main-theorem migration: it reverses the recorded compatibility modifiers and
compares its baseline source bodies byte-for-byte.

Every packaged Lean file uses the module system and has fewer than 10,000 lines.
The standalone Challenge has fewer than 300 lines and 32 KiB.

```sh
lake build
python3 scripts/check_package.py
bash scripts/audit_corollaries.sh
lake comparator
```

For a fresh build of every source with bounded concurrency:

```sh
lake env python3 scripts/rebuild.py --jobs 2
```

The rebuild writes source and dependency hashes, timings and diagnostics under
`.lake/palomar-check`. `validation/corollary-build.json` records source hashes
and the endpoints from verification of the independent proof library. The
current selection in `comparator.json` is a subset of those verified results.

Comparator checks all seven statements, the permitted axioms, and replay in
Lean's kernel. Independent replay uses con-leche and con-ron with `--verified`.
The export/replay commands are in `scripts/verify_corollaries.py`; they use
Lean's bundled `leanexport` and the configured endpoints.

The `Palomar mechanical preflight` workflow invokes Palomar's complete protected
verifier in `full` mode at a pinned pipeline commit. Consult its result for the
exact submitted source commit. A local build is not a substitute for that
workflow, and a workflow pass is not an editorial decision or registration.
This document does not predeclare a pending run's outcome. No independent human
referee report is asserted.

Toolchain: Lean 4.36.0. Mathlib is pinned by the committed manifest to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The only permitted axioms are
`propext`, `Quot.sound`, and `Classical.choice`.
