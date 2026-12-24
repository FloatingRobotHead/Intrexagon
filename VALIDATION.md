# Verification of the replacement package

This package uses the uploaded `Intrexagon-Lean.zip`, with a standalone statement interface for the universal Intrexagon theorem and all sixteen proof-map corollaries. Historical checks of the earlier selected-corollary package do not certify this replacement.

## Reproduce the checks

Use Lean 4.36.0 and the dependencies pinned in `lake-manifest.json`.

```sh
lake update
python3 scripts/check_package.py
lake env python3 scripts/rebuild.py --jobs 4
lake env python3 scripts/verify_endpoints.py
```

The source check reverses each recorded module and compatibility edit and compares every source hash against the uploaded archive. It also checks module headers, source-size limits, the independent Challenge imports, the seventeen selected endpoints, and the corollary import boundaries.

The bounded rebuild compiles every submitted Lean module from source. It rejects proof modules whose compiler diagnostics report `sorry`; the seventeen intentional Challenge proof holes are allowed. Logs and source/dependency hashes are written under `.lake/palomar-check`. `--resume` reuses an object only when its recorded source and dependency hashes match.

The endpoint check exports the selected declarations from the newly built objects, runs Comparator's statement and permitted-axiom checks and Lean kernel replay, and requires acceptance by `con-ron --verified`. Logs and export hashes are written under `.lake/endpoint-check`.

If the host cannot create bubblewrap's network namespace, the endpoint script accepts `--no-sandbox` for local verification. This explicitly lacks the process isolation of the official workflow and is not a substitute for it. It does not relax axiom, statement, or kernel checks.

A normal Lake build and protected comparison can also be run:

```sh
lake build
lake comparator
```

## Repository layout

Supporting modules are grouped under `Proof/Geometry`, `Proof/Tame`, and `Proof/Intrexagon`. The standalone `Challenge.lean`, `Solution.lean`, and `Poster.lean` remain at the repository root. Lake preserves each module's original import name.

All 1,656 Lean files are unchanged from commit `d1369dad6521fb2b3031b3a43213528ce37a0a3a`; 1,653 supporting files were moved. A fresh build of the organized layout succeeds, and the newly exported Challenge and Solution match the previously kernel-checked exports byte for byte. [The layout report](validation/layout-check.json) records those hashes and the reduction from 665 to 14 top-level files.

## Status

All 1,656 submitted Lean modules compile successfully with Lean 4.36.0. All seventeen selected statements pass Comparator, the permitted-axiom check, Lean kernel replay, and the verified con-ron kernel. The local endpoint check used `--no-sandbox` because this host cannot create bubblewrap network namespaces; the protected GitHub workflow is a separate check.

The upstream source, metadata/provenance, JSON-schema, and Comparator-configuration checks pass. All 1,654 original source hashes reconstruct after reversing the recorded conversion edits.

Evidence: [build summary](validation/local-build.json), [endpoint/export report](validation/endpoints.json), [Comparator log](validation/comparator.log), and [upstream static checks](validation/static-checks.json). Full rebuild logs remain reproducible under `.lake/palomar-check`.

## Palomar preflight

`.github/workflows/palomar.yml` invokes the full protected Palomar verifier at pinned pipeline commit `da3848c7ad9afbcc0b500209447885d2578bd38a`. Its result applies to the exact source commit displayed in the workflow. A local pass is not an editorial decision or registry registration.

The only permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`. No independent human referee report is asserted.
