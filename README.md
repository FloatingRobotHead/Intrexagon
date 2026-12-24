# The Intrexagon theorem

For every nontrivial continuous knot in ℝ³, there exist six distinct points on the knot such that connecting them by straight segments in the order they appear, and closing the polygon, forms an inscribed hexagonal trefoil.

**Authors:** Gabriel Aiden · Erez Aiden · Jason Cantarella · Dimos Gkountaroulis · Guy Nir · DeWitt Sumners

[![Six points on a knot — the Intrexagon proof map](docs/Intrexagon-Proof-Map.webp)](docs/Intrexagon-Proof-Map.pdf)

[View the full-resolution poster](docs/Intrexagon-Proof-Map.webp) · [Read the PDF](docs/Intrexagon-Proof-Map.pdf) · [Download the interactive HTML](https://github.com/FloatingRobotHead/Intrexagon/raw/refs/heads/palomar/full-intrexagon/docs/Intrexagon-Proof-Map.html)

The interactive HTML opens locally in a browser: select a result to see its proof idea, Lean statement, and references. The poster's line counts describe the supplied source before module conversion.

## Corollaries

The following sixteen results hold for all nontrivial knots, including wild
knots, as corollaries of the Intrexagon theorem. Their proofs use the theorem's
statement and are verified with Lean and con-ron. The exact conventions are in
[Challenge.lean](Challenge.lean) and [MATHEMATICS.md](MATHEMATICS.md).

| Result | Consequence |
| --- | --- |
| [Strict Fáry–Milnor](Proof/Geometry/Curvature.lean) | Total curvature is strictly greater than 4π. |
| [Second hull](Proof/Geometry/HullPoint.lean) | The second hull is nonempty under the stated plane-contact convention. |
| [Milnor’s six-point theorem](Proof/Geometry/Family.lean) | Some plane section has at least six connected components, without a finite-crookedness assumption. |
| [Second-hull segment](Proof/Geometry/Segment.lean) | The second hull contains a nondegenerate closed segment. |
| [Crookedness bound](Proof/Geometry/Crooked.lean) | Every nonzero linear height has at least two local-maximum points; plateau points count separately. |
| [Four-point sections](Proof/Geometry/FourLevels.lean) | For every nonzero normal, some plane meets the knot in at least four distinct points, avoiding any prescribed finite set of levels. |
| [Open family of planes](Proof/Geometry/Family.lean) | A nonempty open family of plane equations gives six section components and at least three maximum components. |
| [Superbridge bound](Proof/Geometry/Index.lean) | The component-count index over continuous ambient-isotopic representatives is at least three. |
| [Solid second hull](Proof/Geometry/Ball.lean) | The second hull has nonempty interior. |
| [Strict visual angle](Proof/Geometry/Visual.lean) | A nonempty open ball off the knot has visual angle greater than 4π. |
| [Six straight sticks](Proof/Geometry/Sticks.lean) | A cover by straight segments needs at least six segments. |
| [Twelve rectilinear sticks](Proof/Geometry/Lattice.lean) | A cover by axis-parallel segments needs at least twelve segments, including with real coordinates. |
| [Fáry’s projection inequality](Proof/Geometry/Projection.lean) | One six-point sample has at least 4π turning in every specified linear plane projection, with the stated collapsed-edge convention. |
| [Calvo’s obstruction](Proof/Geometry/Calvo.lean) | A continuous straight-edge motion to a cyclic shift or reversal of the chosen hexagon must lose embeddedness. |
| [Rational degree bound](Proof/Geometry/Harmonic.lean) | A common-denominator polynomial representation covering the knot except possibly one point has degree bound at least six. |
| [Harmonic degree bound](Proof/Geometry/Harmonic.lean) | A finite trigonometric representation covering the knot has highest frequency at least three. |

**There are many more corollaries of the Intrexagon theorem.**

## Reading and checking the development

The supporting proof is organized in [Proof/](Proof/README.md), with folders for geometry, the foundational development, and the universal theorem.

- [Challenge.lean](Challenge.lean): standalone definitions and the seventeen statements of record, importing only Mathlib.
- [Solution.lean](Solution.lean): proofs of those same statements from the development.
- [Poster.lean](Poster.lean): entry point for the uploaded theorem and corollaries.
- [MATHEMATICS.md](MATHEMATICS.md): conventions, source correspondence, and literature context.
- [VALIDATION.md](VALIDATION.md): reproducible checks and the status of this replacement package.
- [formalization.yaml](formalization.yaml): authorship, provenance, and automation disclosure.

The historical `Tame` namespace does not impose a tameness hypothesis. The main theorem covers continuous knots without additional regularity assumptions.

## Development and use of AI

The initial concept came from a biological collaboration in which we investigated
how frequently inscribed hexagonal trefoils appear in knots, with the goal of
developing methods to identify knotting in cellular genomes. As part of this
work, we searched online knot databases and found that every nontrivial knot
we examined contained an inscribed hexagonal trefoil. We then used Claude
Fable, ChatGPT Astra 6.2, and ChatGPT Astra 6.3 to prove and repeatedly
generalize theorems guaranteeing the appearance of inscribed hexagonal
trefoils in increasingly large classes of knots. Ultimately, we arrived at
the general result submitted here. Early versions of the proofs combined
arguments by the authors and ChatGPT. At later stages of generalization,
we used ChatGPT to develop the substantive mathematical proof and then
formalize it in Lean.
