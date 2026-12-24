# The Intrexagon theorem

For every nontrivial continuous knot in ℝ³, there exist six distinct points on the knot such that connecting them by straight segments in the order they appear, and closing the polygon, forms an inscribed hexagonal trefoil.

**Authors:**

- Gabriel Aiden
- Erez Aiden
- Jason Cantarella
- Dimos Gkountaroulis
- Guy Nir
- DeWitt Sumners

![Six points on a knot — the Intrexagon proof map](docs/Intrexagon-Proof-Map.webp)

**[Open the interactive poster](https://floatingrobothead.github.io/Intrexagon/Intrexagon-Proof-Map.html)**

## Corollaries

The poster describes both the geometry of the inscribed trefoil hexagon and its consequences for the original knot.

### Geometry of the inscribed hexagon

Every nontrivial continuous knot contains a trefoil hexagon with the following properties.

| Result | Consequence |
| --- | --- |
| [Alternating quadrisecant](Proof/Geometry/Crossings.lean) | A straight line meets four edges at distinct points whose order along the hexagon alternates relative to their order along the line. These points lie on the hexagon's edges, not necessarily on the original knot. |
| [Alternating plane](Proof/Geometry/Planes.lean) | A plane strictly separates the odd and even vertices. Small changes to the plane preserve the six alternating signs. |
| [Triangle piercing](Proof/Geometry/Core.lean) | An edge pierces each consecutive triangle of vertices. No plane weakly separates two complementary triples of vertices. |
| [Angles](Proof/Geometry/Simple.lean) and [orientation](Proof/Geometry/Calvo.lean) | The six interior angles sum to less than 2π. During continuous motion through embedded hexagons, every consecutive quadruple of vertices keeps its orientation. |

### Consequences for the knot

The following results hold for all nontrivial knots, including wild
knots, as corollaries of the Intrexagon theorem. Their proofs use the theorem's
statement and are verified with Lean and con-ron. The exact conventions are in
[Challenge.lean](Challenge.lean) and [MATHEMATICS.md](MATHEMATICS.md).
All sixteen numbered poster corollaries are covered below, with related strengthenings grouped under a single result: second hull, solid second hull, and hull segment share one row; Milnor's six-point theorem and the open family of planes share another.

| Result | Consequence |
| --- | --- |
| [Fáry–Milnor](Proof/Geometry/Curvature.lean) | Total curvature is strictly greater than 4π. |
| [Second hull](Proof/Geometry/Ball.lean) | Under the stated plane-contact convention, the second hull has nonempty interior and contains a nondegenerate closed segment. |
| [Milnor’s six-point theorem](Proof/Geometry/Family.lean) | A nonempty open family of plane equations gives sections with at least six connected components, without a finite-crookedness assumption. |
| [Crookedness bound](Proof/Geometry/Crooked.lean) | Every nonzero linear height has at least two local-maximum points; plateau points count separately. |
| [Four-point sections](Proof/Geometry/FourLevels.lean) | For every nonzero normal, some plane meets the knot in at least four distinct points, avoiding any prescribed finite set of levels. |
| [Superbridge bound](Proof/Geometry/Index.lean) | The component-count index over continuous ambient-isotopic representatives is at least three. |
| [Visual angle](Proof/Geometry/Visual.lean) | A nonempty open ball off the knot has visual angle greater than 4π. |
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
- [Poster.lean](Poster.lean): entry point for the theorem and corollaries.
- [MATHEMATICS.md](MATHEMATICS.md): conventions, source correspondence, and literature context.
- [VALIDATION.md](VALIDATION.md): reproducible checks and verification results.
- [formalization.yaml](formalization.yaml): authorship, provenance, and automation disclosure.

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
