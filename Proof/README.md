# Guide to the proof

Start with [the seventeen statements](../Challenge.lean), their [submission proofs](../Solution.lean), or the [theorem and corollary entry point](../Poster.lean).

The supporting Lean modules are grouped here:

| Folder | Contents |
| --- | --- |
| [Geometry](Geometry/) | Geometric and topological tools, trefoil geometry, and the sixteen corollaries. |
| [Tame](Tame/) | Foundational knot definitions and the earlier stages used by the full proof. The namespace name does not impose a hypothesis on the final theorem. |
| [Intrexagon](Intrexagon/) | The universal proof, ending at [Universal.lean](Intrexagon/Universal.lean). |

For the corollaries, useful starting points are [Curvature.lean](Geometry/Curvature.lean), [HullPoint.lean](Geometry/HullPoint.lean), [Family.lean](Geometry/Family.lean), and [the full result list](../README.md#corollaries).

See [MATHEMATICS.md](../MATHEMATICS.md) for definitions, conventions, and the correspondence with the poster. [VALIDATION.md](../VALIDATION.md) explains how to reproduce the checks.

Lake assigns these folders to their original Lean module names. For example, `Proof/Geometry/Curvature.lean` is still imported as `Curvature`, and `Proof/Intrexagon/Universal.lean` as `Intrexagon.Universal`.
