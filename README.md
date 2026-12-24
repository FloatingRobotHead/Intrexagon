# The Intrexagon theorem

For every nontrivial continuous knot in ℝ³, there exist six distinct points on the knot such that connecting them by straight segments in the order they appear, and closing the polygon, forms an inscribed hexagonal trefoil.

**Authors:**

- Gabriel Aiden
- Erez Aiden
- Jason Cantarella
- Dimos Goundaroulis
- Guy Nir
- De Witt L. Sumners

## Corollaries

The corollaries are proved here from only the Intrexagon theorem. Extensions and stronger conclusions are identified below alongside new proofs of existing bounds. The references compare statements; their proofs are not used in these derivations.

Their proofs are verified with Lean and con-ron. The exact conventions are in
[Challenge.lean](Challenge.lean) and [MATHEMATICS.md](MATHEMATICS.md).

| Result | Result proved here | What changed |
| --- | --- | --- |
| [Fáry–Milnor](Proof/Geometry/Curvature.lean) | Total curvature is strictly greater than 4π. | Different proof of the classical strict bound. [Milnor](MATHEMATICS.md#01-strict-fárymilnor). |
| [Second hull](Proof/Geometry/Ball.lean) | Under the stated plane-contact convention, the second hull has nonempty interior and contains a nondegenerate closed segment. | Nonempty interior for all nontrivial continuous knots, using the stated contact convention; earlier interior results treat polygonal knots. [CKKS; Petrunin–Stadler](MATHEMATICS.md#09-solid-second-hull). |
| [Milnor’s six-point theorem](Proof/Geometry/Family.lean) | A nonempty open family of plane equations gives sections with at least six connected components, without a finite-crookedness assumption. | Removes the finite-crookedness assumption and gives an open family of planes. [Milnor](MATHEMATICS.md#03-milnors-six-point-theorem). |
| [Alternating quadrisecant](Proof/Geometry/Crossings.lean) | Every nontrivial knot contains an inscribed trefoil hexagon with an alternating quadrisecant. The four intersection points lie on the hexagon's edges. | Finds such a hexagon in every nontrivial continuous knot; the quadrisecant is of the hexagon. [Hexagon geometry](MATHEMATICS.md#07-open-family-of-planes). |
| [Crookedness bound](Proof/Geometry/Crooked.lean) | Every nonzero linear height has at least two local-maximum points; plateau points count separately. | Recovers the bound of two with an explicit convention for flat peaks. [Milnor](MATHEMATICS.md#05-crookedness-bound). |
| [Four-point sections](Proof/Geometry/FourLevels.lean) | For every nonzero normal, some plane meets the knot in at least four distinct points, avoiding any prescribed finite set of levels. | Adds avoidance of any prescribed finite set of levels. [Earlier four-section result](MATHEMATICS.md#06-four-point-sections). |
| [Superbridge bound](Proof/Geometry/Index.lean) | The component-count index over continuous ambient-isotopic representatives is at least three. | Uses continuous representatives and counts components of local maxima; retains the numerical bound of three. [Kuiper](MATHEMATICS.md#08-superbridge-bound). |
| [Visual angle](Proof/Geometry/Visual.lean) | A nonempty open ball off the knot has visual angle greater than 4π. | Replaces a one-point ≥ 4π conclusion with > 4π throughout an open ball, without a finite-curvature assumption. [CKS; CKKS](MATHEMATICS.md#10-strict-visual-angle). |
| [Six straight sticks](Proof/Geometry/Sticks.lean) | A nontrivial knot made of straight segments needs at least six segments. | Different proof of the classical six-stick bound. [Calvo](MATHEMATICS.md#11-six-straight-sticks). |
| [Twelve rectilinear sticks](Proof/Geometry/Lattice.lean) | A nontrivial knot made of axis-parallel straight segments needs at least twelve segments, even with arbitrary real coordinates. | Recovers the classical twelve-stick bound directly for real coordinates. [Lattice-stick results](MATHEMATICS.md#12-twelve-rectilinear-sticks). |
| [Fáry’s projection inequality](Proof/Geometry/Projection.lean) | One six-point sample has at least 4π turning in every specified linear plane projection, with the stated collapsed-edge convention. | One fixed six-point sample works for every specified projection, including oblique projections and the stated collapsed-edge cases. [Fáry](MATHEMATICS.md#13-fárys-projection-inequality). |
| [Calvo’s obstruction](Proof/Geometry/Calvo.lean) | A continuous straight-edge motion from the chosen hexagon to its one-step cyclic shift or its reversal fixing the first vertex must lose embeddedness. | Finds a hexagon with this obstruction inside every nontrivial continuous knot. [Calvo](MATHEMATICS.md#14-calvos-obstruction). |
| [Rational degree bound](Proof/Geometry/Harmonic.lean) | A common-denominator polynomial representation covering the knot except possibly one point has degree bound at least six. | A direct six-root argument for the stated common-denominator representation. [Rational-knot degree results](MATHEMATICS.md#15-rational-degree-bound). |
| [Harmonic degree bound](Proof/Geometry/Harmonic.lean) | A finite trigonometric representation covering the knot has highest frequency at least three. | A direct six-root argument for the classical frequency bound. [Trautwein; Jin; Kuiper](MATHEMATICS.md#16-harmonic-degree-bound). |

**There are many more corollaries of the Intrexagon theorem.**

![Six points on a knot — the Intrexagon proof map](docs/Intrexagon-Proof-Map.webp)

**[Open the interactive poster](https://floatingrobothead.github.io/Intrexagon/Intrexagon-Proof-Map.html)**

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
