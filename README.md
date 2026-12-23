# The intrexagon theorem

- For every nontrivial knot in ℝ³, there exist six distinct points on the knot such that connecting them by straight segments in the order they appear on the knot, and closing the polygon, forms an inscribed hexagonal trefoil.


## Corollaries

The following eight results hold for all nontrivial knots, including wild
knots, as corollaries of the Intrexagon theorem. Their proofs use the theorem's
statement alone and are verified with Lean and con-leche.

| Result | Consequence |
| --- | --- |
| Fáry–Milnor | Total curvature, defined as the supremum of turning angles of inscribed polygons, is strictly greater than 4π. |
| Second hull | The second hull is nonempty under the stated plane-contact convention. |
| Milnor six-point theorem | Some plane section has at least six connected components, hence six distinct knot points, without a finite-crookedness assumption. |
| Second-hull segment | The second hull contains a nondegenerate closed line segment. |
| Crookedness bound | Every nonzero linear height has at least two distinct local-maximum points. |
| Four-point sections in every direction | In each plane direction, some parallel plane contains at least four distinct points of the knot. |
| Open family of six-point sections | A nonempty open family of plane parameters gives six-component sections and at least three connected components of local maxima. |
| Superbridge bound | The component-count superbridge index defined here is at least three, over all continuous ambient-isotopic representatives. |

See [MATHEMATICS.md](MATHEMATICS.md) for the contact and maximum-counting
conventions. The [full development](Intrexagon/MainTheorem.lean) also contains
other corollaries, which are outside the eight selected here.

## Authors

- Gabriel Aiden
- Erez Aiden
- Jason Cantarella
- Dimos Gkountaroulis
- Guy Nir
- DeWitt Sumners


## Palomar submission

The standalone statement is [Challenge.lean](Challenge.lean);
[Solution.lean](Solution.lean) applies the full theorem.
The nine compared endpoints are the universal Intrexagon theorem and the eight
corollaries above, all covering nontrivial continuous knots, including wild
knots. See
[MATHEMATICS.md](MATHEMATICS.md) for definitions and literature,
[formalization.yaml](formalization.yaml) for provenance, and
[VALIDATION.md](VALIDATION.md) for reproducible verification.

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
