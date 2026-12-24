# The Intrexagon theorem

For every nontrivial continuous knot in ℝ³, there exist six distinct points on the knot such that connecting them by straight segments in the order they appear, and closing the polygon, forms an inscribed hexagonal trefoil.

**Authors:** Gabriel Aiden · Erez Aiden · Jason Cantarella · Dimos Gkountaroulis · Guy Nir · DeWitt Sumners

[![Six points on a knot — the Intrexagon proof map](docs/Intrexagon-Proof-Map.webp)](docs/Intrexagon-Proof-Map.pdf)

[View the full-resolution poster](docs/Intrexagon-Proof-Map.webp) · [Read the PDF](docs/Intrexagon-Proof-Map.pdf) · [Download the interactive HTML](https://github.com/FloatingRobotHead/Intrexagon/raw/refs/heads/palomar/full-intrexagon/docs/Intrexagon-Proof-Map.html)

The interactive HTML opens locally in a browser: select a result to see its proof idea, Lean statement, and references. The poster's line counts describe the supplied source before module conversion.

## Corollaries

The submission interface contains the Intrexagon theorem and all sixteen results on the proof map. The statements use the explicit definitions in [Challenge.lean](Challenge.lean); their implementations apply the uploaded development in [Solution.lean](Solution.lean).

| Map | Result | Conclusion |
| --- | --- | --- |
| #01 | [Strict Fáry–Milnor](Curvature.lean) | Total curvature is strictly greater than 4π. |
| #02 | [Second hull](HullPoint.lean) | The second hull is nonempty. |
| #03 | [Milnor’s six-point theorem](Family.lean) | Some plane section has at least six connected components, without a finite-crookedness assumption. |
| #04 | [Hull segment](Segment.lean) | The second hull contains a segment of positive length. |
| #05 | [Crookedness bound](Crooked.lean) | Every nonzero linear height has at least two local-maximum points; plateau points count separately. |
| #06 | [Four-point sections](FourLevels.lean) | For every nonzero normal, some plane meets the knot in at least four distinct points, avoiding any prescribed finite set of levels. |
| #07 | [Open family of planes](Family.lean) | One six-point sample gives six section components and at least three maximum components throughout a nonempty open family of plane equations. |
| #08 | [Superbridge bound](Index.lean) | The component-count index over continuous ambient-isotopic representatives is at least three. |
| #09 | [Solid second hull](Ball.lean) | The second hull has nonempty interior. |
| #10 | [Strict visual angle](Visual.lean) | A nonempty open ball off the knot has visual angle greater than 4π. |
| #11 | [Six straight sticks](Sticks.lean) | A cover by straight segments needs at least six segments. |
| #12 | [Twelve rectilinear sticks](Lattice.lean) | A cover by axis-parallel segments needs at least twelve segments, including with real coordinates. |
| #13 | [Fáry’s projection inequality](Projection.lean) | One six-point sample has at least 4π turning in every specified linear plane projection, with the stated collapsed-edge convention. |
| #14 | [Calvo’s obstruction](Calvo.lean) | A continuous straight-edge motion to a cyclic shift or reversal of the chosen hexagon must lose embeddedness. |
| #15 | [Rational degree bound](Harmonic.lean) | A common-denominator polynomial representation covering the knot except possibly one point has degree bound at least six. |
| #16 | [Harmonic degree bound](Harmonic.lean) | A finite trigonometric representation covering the knot has highest frequency at least three. |

**There are many more corollaries of the Intrexagon theorem.**

## Reading and checking the development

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
