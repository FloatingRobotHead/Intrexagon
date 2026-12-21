# The Intrexagon theorem for all knots

Every nontrivial continuous embedding of a circle in Euclidean three-space
contains six points in cyclic order whose consecutive straight chords form
an embedded trefoil. The statement includes tame and wild knots, without
analyticity, smoothness, finite length or a curvature assumption.

## Exact statement

`Challenge.lean` imports only Mathlib and defines every project-specific
notion used by its sole theorem, `PalomarIntrexagon.universal_intrexagon`.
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

## Mathematical context

Cole Hugelmeyer's [Inscribed Trefoil Knots](https://arxiv.org/abs/1804.09818)
proves the six-point conclusion for analytic parametrizations with nonzero
derivative and nonzero quadratic Conway coefficient. Jonah Yoshida's
[smooth-knot result](https://arxiv.org/abs/2410.05543) treats an odd quadratic
coefficient and also establishes both handednesses in the analytic case.
The submitted statement removes those regularity and coefficient hypotheses
and includes wild embeddings. It does not claim to formalize their proofs.

This is a geometric knot-theory claim of interest to researchers studying
inscribed polygons, knot invariants, and wild embeddings. Its generality
requires careful review of the explicit definitions. The literature account
is not an exhaustive novelty search or a claim of priority.

## Provenance and scope

Gabriel Aiden directed the project with substantial AI assistance in its
mathematics, code and checking. The public baseline is
[`54235e537557f6317a0af946a19264a648c1aed6`](https://github.com/FloatingRobotHead/Intrexagon/tree/54235e537557f6317a0af946a19264a648c1aed6).
The package retains the baseline's proof sections, separated into files that
meet Palomar's size and module requirements. The migration inventory records
hashes of the preserved bodies; a separate compatibility inventory records
visibility modifiers required by the module system. Legacy elaboration settings
are made explicit. These changes do not change theorem statements or proofs. Existing source attribution, including the
adapted knot-complement section credited to Tomás Correia, remains present.

One theorem is selected for registration. Classical corollaries and examples
remaining in the inherited source are not additional registered claims.
No independent human peer review or completed Palomar registration is asserted.
