# The Intrexagon theorem for all knots

Every nontrivial continuous embedding of a circle in Euclidean three-space
contains six points in cyclic order whose consecutive straight chords form
an embedded trefoil. The statement includes tame and wild knots, without
analyticity, smoothness, finite length or a curvature assumption.

## Exact statement

`Challenge.lean` imports only Mathlib and defines every project-specific
notion used by seven compared theorems: the universal Intrexagon theorem and six
corollary formulations in three families.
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

The corollaries start from `universal_certificate` on the original continuous
knot. `CertificateConsequences.lean` reads the certificate's signed affine
relations and positive coefficient inequalities. These yield a segment witness
for the second hull and alternating signs for planes through three consecutive
vertices. This step uses no tameness assumption.

`FaryMilnor.lean` splits the six-edge turning into two direction circuits and
proves that their combined turning is strictly greater than four pi. The six
ordered samples are one of the polygons in the definition of total curvature,
so the same strict lower bound holds for its supremum, allowing infinity.

`DirectHull.lean` transfers the finite segment witness to the original knot.
Its contact formulation uses continuity to isolate excursions bounded by zeros
of each plane equation. `BridgeBound.lean` constructs a plane whose values
alternate strictly on the six vertices. The intermediate value theorem gives
one contact in each intervening open arc; injectivity of the knot makes the
six spatial contact points distinct. `Universal.lean` exposes these conclusions
without a tameness hypothesis.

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

The selected claims include strict polygonal total curvature greater than
4π, the second hull with a nondegenerate segment and its specified plane-contact
convention, and a plane with six separated contacts and six distinct knot points.
The contact result makes no transversality or component-count assertion. No independent human peer review is asserted.
