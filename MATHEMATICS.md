# The Intrexagon theorem for all knots

Every nontrivial continuous embedding of a circle in Euclidean three-space
contains six points in cyclic order whose consecutive straight chords form
an embedded trefoil. The statement includes tame and wild knots, without
analyticity, smoothness, finite length or a curvature assumption.

## Exact statement

`Challenge.lean` imports only Mathlib and defines every project-specific
notion used by nine compared theorems: the universal Intrexagon theorem and eight
corollaries.
A knot is a continuous period-one map from the real line, injective on
`[0,1)`. Periodicity induces a continuous map from the parameter circle;
injectivity on a fundamental interval makes that map injective. Compactness
of the circle and the Hausdorff property of Euclidean space make it an
embedding. Thus no local flatness or tameness is hidden in this representation.

Nontriviality means absence of an ambient isotopy from the knot image to
the round circle. An ambient isotopy is a family of homeomorphisms starting
at the identity, jointly continuous in time and space, with jointly
continuous inverses. The conclusion supplies six strictly increasing
parameters in `[0,1)`. Consecutive vertices, including the last-to-first
pair, are joined by affine straight edges. The half-open edge parameter
domain assigns each shared vertex once; injectivity of `polygonMap`
excludes all other overlaps. The polygon image is ambient isotopic to one
of the two standard torus-trefoil images.

The conclusion refers to the original embedding and its original straight
chords. It asserts at least one handedness, not that both must occur.

## Proof connection

`Solution.lean` repeats the standalone definitions and constructs a
`Tame.Knot` using the same curve, periodicity, continuity and injectivity
fields. It applies `Tame.universal_intrexagon` directly. Lean checks the
definitional agreement; Comparator checks the standalone statement against
this implementation. The historical namespace `Tame` does not impose a
tameness hypothesis: the full theorem's type has none.

In the source, failure of the strict six-point certificate yields arbitrarily
small passage boxes (`boxes_of_no_certificate`). The chart construction then
gives an unknot isotopy (`unknot_of_no_certificate`). Contraposition yields
`universal_certificate`; the certificate-to-trefoil result yields
`universal_intrexagon`. These names identify the formal argument, rather than
replacing its proof with an assumed certificate or classification theorem.

## Corollary proofs

The forty modules in `Intrexagon/Consequences` form a separate proof library.
They import Mathlib and each other, without importing the main Intrexagon proof.
Their sole Intrexagon premise is `IndependentIntrexagon.IntrexagonTheorem`:
every nontrivial continuous knot has an inscribed trefoil hexagon. They do not
access the certificate or its construction. `Bridge.lean` supplies this premise
using only `Tame.universal_intrexagon`; `Solution.lean` applies the resulting
corollaries to the same underlying continuous curve.

`Arbitrary.lean` derives the finite geometric facts from an arbitrary embedded
trefoil hexagon. Its nontriviality obstruction is proved by the independent
three-sheet covering construction in `Turns.lean`, `Sheets.lean`, `Transport.lean`,
`Axes.lean`, `Round.lean`, `Projection.lean`, `Radial.lean`, `Parametrize.lean`, and
`TorusObstruction.lean`. These give noncommuting loops for the trefoil complement
and commuting loops for the round-circle complement. No external knot-specific
nontriviality theorem is assumed.

`CoreThree.lean` proves Fáry–Milnor, nonemptiness of the second hull, and the
six-component plane-section result. `Further.lean` proves the segment, crookedness,
four-point sections, open six-component sections, and superbridge bounds. All
eight statements apply to arbitrary nontrivial continuous knots.

## Corollary conventions

- Total curvature is the supremum of total exterior turning over all cyclic
  polygonal samples with at least three distinct parameters. It takes values
  in the extended nonnegative reals, so infinite curvature is allowed.
- The second hull uses the explicit `Wave`/`FourCuts` convention in
  `Challenge.lean`. Alternating weak and strict inequalities allow a glancing
  contact to count twice. The segment claim does not assert nonempty interior.
- `SixAt` gives six points in distinct connected components of one plane
  section. Thus the points are distinct, but transversality is not asserted.
- `peaks` counts distinct knot points at which a height has a non-strict local
  maximum. `peakComponents` instead counts connected components of that set,
  grouping connected flat maxima. Both allow infinity.
- The open family is open in continuous linear functional/level coordinates.
  One fixed inscribed hexagon witnesses alternating heights throughout it.
- `superbridgeIndex` is the infimum over all continuous ambient-isotopic
  representatives of the supremum, over nonzero linear heights, of
  `peakComponents`. The bound concerns precisely this component-count
  extension; it does not silently impose genericity or smoothness.

The full development also proves additional conclusions, including dyadic
sampling results in `MainTheorem.lean`. Those are not among the nine compared
endpoints selected for this submission.

## Mathematical context

Cole Hugelmeyer's [Inscribed Trefoil Knots](https://arxiv.org/abs/1804.09818)
proves a six-point conclusion for analytic parametrizations with nonzero
derivative and nonzero quadratic Conway coefficient. The theorem submitted
here applies to all nontrivial continuous knots, including wild knots.
Its Lean proof does not import or formalize that paper's proof.

This is a geometric knot-theory claim of interest to researchers studying
inscribed polygons, knot invariants, and wild embeddings. Its generality
requires careful review of the explicit definitions. The literature account
is not an exhaustive novelty search or a claim of priority.

## Scope and production

Gabriel Aiden directed the mathematics and Lean formalization with substantial
AI assistance. The Lean proof is included in this repository.

The selected claims are the main theorem and the eight corollaries listed in
the README, with the definitions above. No independent human peer review is
asserted.
