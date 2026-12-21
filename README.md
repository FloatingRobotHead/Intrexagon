# The intrexagon theorem

- For every nontrivial knot in ℝ³, there exist six distinct points on the knot such that connecting them by straight segments in the order they appear on the knot, and closing the polygon, forms an inscribed hexagonal trefoil.

This work arose from collaboration with:

- De Witt Sumners
- Dimos Goundaroulis
- Erez Aiden
- Guy Nir
- Jason Cantarella


## Palomar submission

The standalone statement is [Challenge.lean](Challenge.lean);
[Solution.lean](Solution.lean) applies the full theorem.
The sole compared endpoint is `PalomarIntrexagon.universal_intrexagon`, covering
all nontrivial continuous knots, including wild knots. See
[MATHEMATICS.md](MATHEMATICS.md) for definitions and literature,
[formalization.yaml](formalization.yaml) for provenance, and
[VALIDATION.md](VALIDATION.md) for reproducible verification.
