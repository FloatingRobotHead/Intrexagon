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
| Fáry–Milnor | Total curvature is strictly greater than 4π. |
| Second hull | Under the stated plane-contact convention, the second hull has nonempty interior and contains a nondegenerate closed segment. (We extended the interior result to all nontrivial continuous knots.) |
| Milnor’s six-point theorem | A nonempty open family of plane equations gives sections with at least six connected components. (We removed the finite-crookedness requirement.) |
| Alternating quadrisecant | Every nontrivial knot contains an inscribed trefoil hexagon with an alternating quadrisecant. The four intersection points lie on the hexagon's edges. |
| Crookedness bound | Every nonzero linear height has at least two local-maximum points; plateau points count separately. |
| Four-point sections | For every nonzero normal, some plane meets the knot in at least four distinct points. (We added the ability to avoid any prescribed finite set of levels.) |
| Superbridge bound | The component-count index over continuous ambient-isotopic representatives is at least three. |
| Visual angle | A nonempty open ball off the knot has visual angle greater than 4π. (We removed the finite-curvature requirement and strengthened ≥ 4π at one point to > 4π throughout an open ball.) |
| Six straight sticks | A nontrivial knot made of straight segments needs at least six segments. |
| Twelve rectilinear sticks | A nontrivial knot made of axis-parallel straight segments needs at least twelve segments, even with arbitrary real coordinates. |
| Fáry’s projection inequality | One six-point sample has at least 4π turning in every specified linear plane projection. (We included oblique projections and the stated collapsed-edge cases.) |
| Calvo’s obstruction | A continuous straight-edge motion from the chosen hexagon to its one-step cyclic shift or its reversal fixing the first vertex must lose embeddedness. (We showed that every nontrivial continuous knot contains a hexagon with this obstruction.) |
| Rational degree bound | A common-denominator polynomial representation covering the knot except possibly one point has degree bound at least six. |
| Harmonic degree bound | A finite trigonometric representation covering the knot has highest frequency at least three. |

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
