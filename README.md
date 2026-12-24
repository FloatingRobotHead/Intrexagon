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

The corollaries are proved here from only the Intrexagon theorem.

Their proofs are verified with Lean and con-ron. The exact conventions are in
[Challenge.lean](Challenge.lean) and [MATHEMATICS.md](MATHEMATICS.md).

| Result | Consequence |
| --- | --- |
| [Fáry–Milnor](Proof/Geometry/Curvature.lean) | Total curvature is strictly greater than 4π. |
| [Second hull](Proof/Geometry/Ball.lean) | Under the stated plane-contact convention, the second hull has nonempty interior and contains a nondegenerate closed segment. **Extension:** applies to every nontrivial continuous knot, including wild knots. [Details](MATHEMATICS.md#09-solid-second-hull). |
| [Milnor’s six-point theorem](Proof/Geometry/Family.lean) | A nonempty open family of plane equations gives sections with at least six connected components. **Improvement:** removes the finite-crookedness requirement. [Details](MATHEMATICS.md#03-milnors-six-point-theorem). |
| [Alternating quadrisecant](Proof/Geometry/Crossings.lean) | Every nontrivial knot contains an inscribed trefoil hexagon with an alternating quadrisecant. The four intersection points lie on the hexagon's edges. |
| [Crookedness bound](Proof/Geometry/Crooked.lean) | Every nonzero linear height has at least two local-maximum points; plateau points count separately. |
| [Four-point sections](Proof/Geometry/FourLevels.lean) | For every nonzero normal, some plane meets the knot in at least four distinct points. **Strengthening:** its level can avoid any prescribed finite set. [Details](MATHEMATICS.md#06-four-point-sections). |
| [Superbridge bound](Proof/Geometry/Index.lean) | The component-count index over continuous ambient-isotopic representatives is at least three. |
| [Visual angle](Proof/Geometry/Visual.lean) | A nonempty open ball off the knot has visual angle greater than 4π. **Strengthening:** > 4π throughout an open ball, rather than ≥ 4π at one point, with no finite-curvature requirement. [Details](MATHEMATICS.md#10-strict-visual-angle). |
| [Six straight sticks](Proof/Geometry/Sticks.lean) | A nontrivial knot made of straight segments needs at least six segments. |
| [Twelve rectilinear sticks](Proof/Geometry/Lattice.lean) | A nontrivial knot made of axis-parallel straight segments needs at least twelve segments, even with arbitrary real coordinates. |
| [Fáry’s projection inequality](Proof/Geometry/Projection.lean) | One six-point sample has at least 4π turning in every specified linear plane projection. **Extension:** includes oblique projections and the stated collapsed-edge cases. [Details](MATHEMATICS.md#13-fárys-projection-inequality). |
| [Calvo’s obstruction](Proof/Geometry/Calvo.lean) | A continuous straight-edge motion from the chosen hexagon to its one-step cyclic shift or its reversal fixing the first vertex must lose embeddedness. **Extension:** such a hexagon can be chosen on every nontrivial continuous knot. [Details](MATHEMATICS.md#14-calvos-obstruction). |
| [Rational degree bound](Proof/Geometry/Harmonic.lean) | A common-denominator polynomial representation covering the knot except possibly one point has degree bound at least six. |
| [Harmonic degree bound](Proof/Geometry/Harmonic.lean) | A finite trigonometric representation covering the knot has highest frequency at least three. |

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
