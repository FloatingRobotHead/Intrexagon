# The intrexagon theorem

**Working draft:** The universal theorem passed the full Palomar preflight at
`d7c83a41901d270b1c0ec6c8c7d7cdbb70ca814b`. The corollary modules in
this branch currently fail the Solution build; its seven-claim comparator has
not passed. This branch must not be submitted as a verified package.

- For every nontrivial knot in ℝ³, there exist six distinct points on the knot such that connecting them by straight segments in the order they appear on the knot, and closing the polygon, forms an inscribed hexagonal trefoil.


## Corollaries

The inscribed hexagonal trefoil gives the following consequences for every
nontrivial knot, including wild knots:

| Result | Consequence |
| --- | --- |
| Fáry–Milnor | Total curvature, defined as the supremum of turning angles of inscribed polygons, is strictly greater than 4π. |
| Second hull | The second hull is nonempty; under the stated plane-contact convention, it contains a nondegenerate line segment. |
| Milnor six-point theorem | Some plane contains six distinct points of the knot, without a finite-crookedness assumption. |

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
The compared endpoints include the universal intrexagon theorem and six
precise statements for the three corollary families, all covering nontrivial
continuous knots, including wild knots. See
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
