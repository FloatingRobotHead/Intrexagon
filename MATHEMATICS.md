# Mathematical statement and proof map

## Main theorem

A knot is a continuous period-one map from ℝ to Euclidean three-space, injective on `[0,1)`. This represents an embedded circle. Nontriviality is the absence of an ambient isotopy to the round circle. The isotopy starts at the identity and has jointly continuous forward and inverse maps.

The conclusion chooses six strictly increasing parameters in `[0,1)`. Their consecutive chords, including the last-to-first chord, form an embedded polygon ambient isotopic to a standard (2,3) torus trefoil of either handedness. It does not assert that both handednesses occur. No additional regularity assumptions are imposed.

`Proof/Intrexagon/Universal.lean` contains the universal proof. `Solution.lean` applies it to the standalone knot definitions in `Challenge.lean`, preserving the curve and every defining field.

The complete proof sources are included in this repository and grouped under `Proof/`. `provenance/source-migration.json` records every source hash and the packaging transformation; compatibility changes are separately recorded there when necessary.

## Conventions and scope

- **Curvature:** supremum of the exterior turning sums over cyclic polygonal samples of at least three distinct parameters, taking values in the extended nonnegative reals.
- **Second hull:** the explicit alternating weak/strict `Wave` and `FourCuts` convention. A tangential contact may count twice. The solid-hull result asserts nonempty interior of this set; the segment follows from interior.
- **Plane sections:** `SixAt` requires six distinct connected components of the section, not just six points on a possibly connected section. No transversality is assumed.
- **Crookedness:** `peaks` counts distinct points which are non-strict local maxima of a height. Distinct points on a plateau count separately. This is different from the component count used below.
- **Superbridge:** `peakComponents` counts connected components of the set of non-strict local-maximum points. The index takes the infimum over continuous ambient-isotopic representatives and the supremum over nonzero linear heights. It is the stated extension, not an unqualified identification with every classical generic convention.
- **Open planes:** openness is in the space of pairs `(continuous linear functional, level)`. The alternating signs guarantee that the normals in the family are nonzero.
- **Visual angle:** supremum of the sums of successive viewing angles over cyclic samples; the selected statement bounds it on an open ball off the knot. The proof uses a single six-point sample.
- **Projection:** projections have the form `I − uH` with `H(u)=1`, including oblique projections. An isolated collapsed edge takes its successor's direction, as defined by `outgoing`.
- **Motion:** the six vertices may leave the original knot. The conclusion is loss of polygon embeddedness during a continuous straight-edge motion to the specified relabelling.
- **Sticks:** the hypotheses give equality between the knot image and a finite union of segments. The rectilinear condition permits arbitrary real coordinates.
- **Rational degree:** the formal statement explicitly gives a common nonvanishing denominator and three polynomial numerators, each of degree at most `n`, whose parametrized image covers the knot except possibly one point. The bound is `6 ≤ n`. It does not claim a bound for every projective notion of rational-knot degree.
- **Harmonic degree:** the image of a trigonometric polynomial of highest frequency at most `d` covers the knot; the conclusion is `3 ≤ d`.

## Correspondence with the poster

The following reference labels and links are carried over from the supplied interactive proof map. They compare statements in the literature with results proved here; their proofs are not used in these derivations. The corollaries take `A : IntrexagonTheorem` explicitly; their import closures exclude `Intrexagon.Universal`. `Poster.lean` supplies this premise using the main theorem.

| Map | Result | Source theorem | Compared theorem |
| --- | --- | --- | --- |
| #01 | Strict Fáry–Milnor | `Tame.fary_milnor` | `PalomarIntrexagon.fary_milnor` |
| #02 | Second hull | `Tame.second_hull` | `PalomarIntrexagon.second_hull` |
| #03 | Milnor’s six-point theorem | `Tame.milnor_six` | `PalomarIntrexagon.milnor_six` |
| #04 | Hull segment | `Tame.second_hull_segment` | `PalomarIntrexagon.second_hull_segment` |
| #05 | Crookedness bound | `Tame.crookedness` | `PalomarIntrexagon.crookedness` |
| #06 | Four-point sections | `Tame.four_avoiding` | `PalomarIntrexagon.four_sections` |
| #07 | Open family of planes | `Tame.open_six` | `PalomarIntrexagon.open_six` |
| #08 | Superbridge bound | `Tame.superbridge_lower` | `PalomarIntrexagon.superbridge_lower` |
| #09 | Solid second hull | `Tame.Solid.solid_second_hull` | `PalomarIntrexagon.solid_second_hull` |
| #10 | Strict visual angle | `Tame.Solid.visual_angle` | `PalomarIntrexagon.visual_angle` |
| #11 | Six straight sticks | `Tame.six_sticks` | `PalomarIntrexagon.six_sticks` |
| #12 | Twelve rectilinear sticks | `Tame.cubic_sticks` | `PalomarIntrexagon.cubic_sticks` |
| #13 | Fáry’s projection inequality | `Tame.fary_projection` | `PalomarIntrexagon.fary_projection` |
| #14 | Calvo’s obstruction | `Tame.forced_collision` | `PalomarIntrexagon.forced_collision` |
| #15 | Rational degree bound | `Tame.rational_degree` | `PalomarIntrexagon.rational_degree` |
| #16 | Harmonic degree bound | `Tame.harmonic_degree` | `PalomarIntrexagon.harmonic_degree` |

## Literature supplied with the proof map

### #01 Strict Fáry–Milnor

Fáry gives ≥ 4π. Milnor proves strictness, and Ekholm, White and Wienholtz give the strict conclusion for simple closed curves by contraposition.

A single embedded trefoil hexagon witnesses the strict inequality. The same six marks also control plane sections.

[Fáry, Thm. 3](https://www.numdam.org/item/BSMF_1949__77__128_0.pdf#page=10); [Milnor, Cor. 4.6](https://people.reed.edu/~ormsbyk/milnor-total-curvature.pdf#page=10); [Ekholm–White–Wienholtz, Cor. 2.2](https://arxiv.org/pdf/math/0405483#page=8).

### #02 Second hull

CKKS proves hull nonemptiness when a curve has a knotted inscribed polygon. Intrexagon supplies that hypothesis for every nontrivial continuous knot; the corollary here is proved directly.

CKKS counts intersection components, with glancing contacts counted twice and a curve contained in the plane counted twice. This development uses the explicit alternating weak/strict `Wave` and `FourCuts` conditions. Tangential contacts may also count twice, but equivalence of the full conventions is not asserted.

[CKKS, Main Theorem](https://arxiv.org/pdf/math/0204106#page=3).

### #03 Milnor’s six-point theorem

Milnor’s Theorem 4.8 explicitly counts six components under a finite-crookedness hypothesis. Adams et al. credit him for the geometric-degree bound.

Choosing one plane from #7 removes the finite-crookedness hypothesis. Six distinct points alone could lie in a single connected subarc.

[Milnor, p. 256](https://people.reed.edu/~ormsbyk/milnor-total-curvature.pdf#page=10); [Adams et al., before Cor. 1.9](https://arxiv.org/pdf/2008.06483#page=3).

### #04 Hull segment

The middle segment of an alternating quadrisecant of a tame knot lies in the second hull.

A short segment follows from interior alone. Its endpoints need not lie on the knot, so this argument does not produce a quadrisecant of the original knot.

[Denne, proof of Thm. 32](https://arxiv.org/pdf/math/0510561#page=35); [survey, §4.2](https://arxiv.org/pdf/1608.02608#page=10).

### #05 Crookedness bound

Crookedness is the minimum count of local maximum points over directions. Milnor proves it is at least two.

A direct argument from alternating heights works for any prescribed nonzero direction, with non-strict local maxima, including flat peaks.

[Milnor, §3 and Cor. 4.5](https://people.reed.edu/~ormsbyk/milnor-total-curvature.pdf#page=9); [Sullivan, Lemma 4.2](https://arxiv.org/pdf/math/0606007v2#page=11).

### #06 Four-point sections

Both credit Milnor with observing that planes in every direction can cut the knot four times.

Four distinct points for each prescribed normal. One may avoid any finite list of levels, including all vertex heights.

[CKKS, p. 1](https://arxiv.org/pdf/math/0204106#page=1); [Denne, §4.2](https://arxiv.org/pdf/1608.02608#page=10).

### #07 Open family of planes

Milnor gives the section bound and Kuiper gives the superbridge inequality. Huh and Jeon describe the triangle piercings, as recorded by Jin and Park. The collinear contacts are on the inscribed polygon.

One ordered trefoil sample works throughout an open set of normals and levels. It controls both the section components and the components of local maxima.

[Milnor, Thm. 4.8](https://people.reed.edu/~ormsbyk/milnor-total-curvature.pdf#page=10); [Adams et al., Def. 1.3](https://arxiv.org/pdf/2008.06483#page=2); [Jin, Prop. 2.2](https://da.lib.kobe-u.ac.jp/da/kernel/E0026804/E0026804.pdf#page=4); [Kuiper · Superbridge index](https://doi.org/10.1007/BF01458068).

### #08 Superbridge bound

Superbridge index strictly exceeds bridge index for nontrivial knots, giving the numerical bound of three.

Here the index takes an infimum over continuous representatives. Intrexagon is applied to each one, counting connected components of local maxima. Kuiper’s classical comparison with bridge index gives a stronger type-dependent bound.

[Kuiper](https://doi.org/10.1007/BF01458068); [Jin, Prop. 2.2](https://da.lib.kobe-u.ac.jp/da/kernel/E0026804/E0026804.pdf#page=4).

### #09 Solid second hull

Cantarella, Kuperberg, Kusner and Sullivan (CKKS) asked about positive volume. Petrunin and Stadler prove nonempty interior for polygonal knots in Theorem 8. Their Observation 10 describes inclusion under inscription.

The result here gives nonempty interior for every nontrivial continuous knot under the stated `Wave`/`FourCuts` convention. Strict alternation of four out of six marks supplies the interior; those marks may vary with the plane. Petrunin–Stadler instead defines polygonal plane counts by the upper-semicontinuous extension from generic planes. These conventions should be kept explicit in comparing the conclusions.

[Cantarella–Kuperberg–Kusner–Sullivan (CKKS), end of §3](https://arxiv.org/pdf/math/0204106#page=4); [Petrunin–Stadler, Thm. 8](https://arxiv.org/pdf/2203.15137v2#page=11); [Petrunin–Stadler, Obs. 10](https://arxiv.org/pdf/2203.15137v2#page=12).

### #10 Strict visual angle

CKKS gives a point with visual angle at least 4π for a nontrivial knot of finite total curvature. CKS also controls the point's location outside an embedded thick tube.

Here one six-point sample gives visual angle greater than 4π throughout a nonempty open ball off any nontrivial continuous knot. No finite-curvature assumption is needed. The result does not assert CKS's outside-the-tube conclusion.

[Cantarella–Kusner–Sullivan, Cor. 16](https://arxiv.org/pdf/math/0103224#page=16); [Thm. 18](https://arxiv.org/pdf/math/0103224#page=17); [CKKS, §4](https://arxiv.org/pdf/math/0204106#page=4).

### #11 Six straight sticks

Six sticks suffice for a trefoil. A figure-eight requires seven, and all other nontrivial knot types require at least eight.

Any finite union of convex pieces equal to the knot needs at least six pieces. Each piece can meet at most one component of the sixfold section.

[Calvo, Thm. 1(i)](https://arxiv.org/pdf/math/9904037v2#page=3).

### #12 Twelve rectilinear sticks

The cubic lattice bound is twelve. Adams et al. prove at least six times the bridge index.

An exact finite union of axis-parallel segments suffices. Rescaling the finitely many levels along each axis in increasing order places the endpoints on the integer lattice without changing the count.

[Janse van Rensburg–Promislow](https://doi.org/10.1142/S0218216599000328); [Huh–Oh, p. 2](https://arxiv.org/pdf/1512.03582#page=2); [Adams et al., Lemma 2.1](https://arxiv.org/pdf/1205.5256#page=2).

### #13 Fáry’s projection inequality

Fáry obtains ≥ 4π of turning for regular planar projections in the proof of Theorem 3.

Choose the six marks before the projection. Their projected polygon turns through ≥ 4π in every planar linear projection, including oblique views and isolated collapsed sides.

[Fáry, p. 136, (18)](https://www.numdam.org/item/BSMF_1949__77__128_0.pdf#page=10); [Petrunin–Stadler, §2](https://arxiv.org/pdf/2203.15137v2#page=4).

### #14 Calvo’s obstruction

A one-step shift and a reversal fixing the first vertex each reverse the curl of a labelled hexagonal trefoil.

Every nontrivial knot has six marks for which either motion must destroy embeddedness if the edges stay straight, even if the marks leave the knot.

[Calvo, p. 12](https://arxiv.org/pdf/math/9904037v2#page=12).

### #15 Rational degree bound

The lower bound follows from the low-degree classification and affine restriction. A degree-six trefoil exists.

Six intersections force six roots. The maximum degree of the numerators and common denominator is ≥ 6 even if the parametrized image misses one point of the knot.

[Björklund, Thm. 1.2](https://arxiv.org/pdf/0905.4186#page=3); [§2.2](https://arxiv.org/pdf/0905.4186#page=5); [D’Mello–Gaba, p. 3](https://arxiv.org/pdf/2107.12823#page=3).

### #16 Harmonic degree bound

Trautwein’s bound, recorded by Jin in Proposition 2.7, puts harmonic index at least as high as superbridge index. Kuiper’s inequality gives the lower bound of three.

The same six roots force 2d ≥ 6 for a Fourier parametrization of degree d. This measures the highest frequency present.

[Needham, p. 11, citing Trautwein](https://arxiv.org/pdf/1708.09124#page=11); [Jin, Prop. 2.2](https://da.lib.kobe-u.ac.jp/da/kernel/E0026804/E0026804.pdf#page=4); [Jin, Prop. 2.7, crediting Trautwein](https://da.lib.kobe-u.ac.jp/da/kernel/E0026804/E0026804.pdf#page=7); [Kuiper](https://doi.org/10.1007/BF01458068).

## Broader context and review

Cole Hugelmeyer's [Inscribed Trefoil Knots](https://arxiv.org/abs/1804.09818) is background for the main inscribed-polygon question; the present statement has no analytic or Conway-polynomial hypothesis. This package does not import that paper's proof. The result concerns geometric knot theory, inscribed polygons, and continuous embeddings. The supplied bibliography is not an exhaustive novelty search or a claim of priority.

The poster is an explanatory artifact. Its short proof excerpts and historical source-line counts do not replace the full Lean dependency closure. The precise compared statements are in `Challenge.lean`. Mechanical build and kernel checks must be distinguished from independent human mathematical review; no such human review is asserted here.
