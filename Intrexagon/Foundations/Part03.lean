module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Path
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UrysohnsLemma
public import Intrexagon.Foundations.Part02

@[expose] public section

/-! ## VertexStars -/
section

/-!
# Exactness on the vertex stars of a terminal triangulation

A positive barycentric coordinate defines an open star. Two points
in this star can be joined through their normalized common part.
-/

@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function StarGraph unitInterval
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X]
    (K : Tower.Complex V) (e : ↥K.points ≃ₜ X)

theorem star_open (i : V) : IsOpen {x : X | 0 < (e.symm x).val i} :=
  isOpen_lt continuous_const ((continuous_apply i).comp e.symm.continuous.subtype_val)

theorem star_exists (x : X) : ∃ i : V, x ∈ {y : X | 0 < (e.symm y).val i} := by
  by_contra h
  have nonpos (i : V) : (e.symm x).val i ≤ 0 := le_of_not_gt fun p => h ⟨i,p⟩
  have le := Finset.sum_nonpos (s := Finset.univ) (fun i _ => nonpos i)
  rw [K.total _ (e.symm x).property] at le
  exact one_pos.not_ge le

theorem star_preconnected (i : V) : IsPreconnected {x : X | 0 < (e.symm x).val i} := by
  apply e.symm.isInducing.isPreconnected_image.mp
  change IsPreconnected (e.symm '' (e.symm ⁻¹' {p : ↥K.points | 0 < p.val i}))
  rw [image_preimage_eq _ e.symm.surjective]
  exact region_preconnected i (fun _ h => h) fun _ x _ y _ m => (lt_min x y).trans_le (m i)

theorem star_cover [T2Space X] [ConnectedSpace X] (stop : ∀ p : ConnectedCover X, ¬ p.Two) :
    Terminal.CoversExact (fun i : V => {x : X | 0 < (e.symm x).val i}) :=
  BitCover.exact_on (fun Z => BitCover.has_section Z stop) id _ _ (K.star_open e)
    (K.star_exists e) (fun _ => Set.Subset.rfl) (K.star_preconnected e) (fun _ _ => id)

end
end WeakSakuma.Tower.Complex
end
end

/-! ## Triangulate -/
section

/-!
# Triangulating the terminal triple

Both boundary and lifted slope are full subcomplexes, of dimension
at most two and one respectively. This uses a single subdivision of
the level, including the seams between the original truncated cells.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial
noncomputable section

theorem FiniteCells.vertex_used {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type} [Fintype J] (A : FiniteCells E J) (i : A.V) :
    ∃ x : ↥A.K.points, 0 < x.val i := by
  classical
  exact ⟨⟨_,A.vertex_coords i⟩,show 0 < Tower.Complex.vertex i i by simp [Tower.Complex.vertex]⟩

/-- The same realization carries a marked curve on the tower and on
either model of the disk. Only its image and the finite tests matter. -/
theorem FiniteCells.marked_curve {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Type} [Fintype J]
    (A : FiniteCells E J) {f : X → E} (emb : IsEmbedding f) (reg : A.region = range f)
    {γ : T → X} (gn : FiniteHulls (f '' range γ) 2)
    (mark : ∀ x ∈ f '' range γ, ∀ y, A.label x ⊆ A.label y → y ∈ f '' range γ) :
    ∃ e : ↥A.K.points ≃ₜ X, (∀ x, f (e x) = A.point x.val) ∧
      (∃ W : Set A.V, ∀ x, e x ∈ range γ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) ∧
      ∀ x, e x ∈ range γ → ({i | x.val i ≠ 0} : Set A.V).ncard ≤ 2 := by
  obtain ⟨e,eq⟩ := A.parametrization emb reg
  have mem (x : ↥A.K.points) : e x ∈ range γ ↔ A.point x.val ∈ f '' range γ := by
    rw [← eq]
    exact (emb.injective.mem_set_image).symm
  exact ⟨e,eq,⟨{i | A.center i ∈ f '' range γ},fun x =>
    (mem x).trans (A.point_marked_iff mark x.property)⟩,
    fun x hx => A.cover_dim gn.flat_cover mark x.property ((mem x).mp hx)⟩

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem triangulate (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (ad : P.Adapted m) :
    Nonempty H.Triangulation := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : CompactSpace H.B.X := H.last.full.compact
  have gm := H.region_hulls
  have gn := H.curve_hulls h em ad
  obtain ⟨I,_,B,r,tests⟩ := hull_cells (isCompact_range H.embed_closed.continuous) gm H.supplementary
  obtain ⟨J,inst,A,reg,mark,extra⟩ := B.mark_hulls gn
  replace reg := reg.trans r
  have face := H.boundary_closed_faces ad A reg (fun k => extra (tests k))
  obtain ⟨e,eq,curve,dim⟩ := A.marked_curve H.embed_closed.isEmbedding reg gn mark
  have mem (x : ↥A.K.points) (S : Set H.B.X) :
      e x ∈ S ↔ A.point x.val ∈ H.embed '' S := by
    rw [← eq]
    exact (H.embed_closed.injective.mem_set_image).symm
  have total : FiniteHulls A.region 4 := by rw [reg]; exact gm
  refine ⟨⟨A.V,A.K,e,A.vertex_used,?_,fun x => A.flat_dim total.flat_cover _ x.property,
    ⟨{i | A.center i ∈ H.embed '' H.interiorSetᶜ},
      fun x => (mem x _).trans (A.point_marked_iff face x.property)⟩,curve,dim⟩⟩
  obtain ⟨v,hv⟩ := ad.affine
  let L : H.Space →ₗ[ℝ] R3 :=
    (∑ i, (LinearMap.proj i : (P.V → ℝ) →ₗ[ℝ] ℝ).smulRight (v i)).comp (LinearMap.fst ℝ _ _)
  have proj (x : H.B.X) : L (H.embed x) = P.e (H.r.q x) := by
    simp only [L,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.sum_apply,
      LinearMap.smulRight_apply,LinearMap.proj_apply]
    exact (hv _).symm
  refine ⟨L ∘ A.center, fun x => ?_⟩
  rw [← proj,eq]
  simp only [FiniteCells.point,map_sum,map_smul,comp_apply]

variable {H}

def Triangulation.star (D : H.Triangulation) (i : D.V) : Set H.B.X :=
  {x | 0 < (D.e.symm x).val i}

open scoped Classical in
def Triangulation.tip (D : H.Triangulation) (v : D.V) : ↥D.K.points :=
  ⟨_,D.K.vertex_mem (D.vertices v).choose.property (D.vertices v).choose_spec.ne'⟩

theorem Triangulation.star_exact (D : H.Triangulation) : Terminal.CoversExact D.star := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : ConnectedSpace H.B.X := H.last.connected H.cg
  exact D.K.star_cover D.e H.last.terminal

end Presentation.Rise
end
end WeakSakuma
end
end

/-! ## FlatLoop -/
section

/-! # A closed polygon marked on a triangulated space -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Tower
noncomputable section

structure FlatLoop {X : Type} [TopologicalSpace X] (γ : T → X) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  e : ↥K.points ≃ₜ X
  vertices : ∀ i, ∃ x : ↥K.points, 0 < x.val i
  marked : ∃ W : Set V, ∀ x, e x ∈ range γ ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  mdim : ∀ x, e x ∈ range γ → ({i | x.val i ≠ 0} : Set V).ncard ≤ 2

attribute [instance] FlatLoop.finite

namespace FlatLoop
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)

def star (i : D.V) : Set X := {x | 0 < (D.e.symm x).val i}

theorem in_star_iff (x : X) (i : D.V) :
    x ∈ D.star i ↔ (D.e.symm x).val i ≠ 0 :=
  ⟨fun h => (show 0 < (D.e.symm x).val i from h).ne',
    fun h => lt_of_le_of_ne (D.K.nonneg _ (D.e.symm x).property i) (Ne.symm h)⟩

theorem star_nonempty (i : D.V) : (D.star i).Nonempty := by
  obtain ⟨x,h⟩ := D.vertices i
  exact ⟨D.e x,by change 0 < (D.e.symm (D.e x)).val i; rwa [D.e.symm_apply_apply]⟩

end FlatLoop

/-- The marked slope in the terminal triangulation is a polygon of the same kind. -/
abbrev Presentation.Rise.Triangulation.asLoop
    {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation) : FlatLoop H.curve :=
  ⟨D.V,D.K,D.e,D.vertices,D.marked,D.mdim⟩

end
end WeakSakuma
end
end

/-! ## MarkDegree -/
section

/-!
# Degree of the marked curve in the star nerve

A nerve edge is marked when both its stars contain the same point of the
marked curve. The map taking an incident marked edge to its other endpoint
is a bijection onto the neighbors of that vertex along the curve.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)
variable (S : Terminal.Skeleton) (e : Fin S.v ≃ D.V)

open scoped Classical in
def curveEdges : Finset (Fin S.e) :=
  Finset.univ.filter fun i => ∃ x ∈ range γ,
    x ∈ D.star (e (S.left i)) ∧ x ∈ D.star (e (S.right i))

theorem mem_curveEdges (i : Fin S.e) :
    i ∈ D.curveEdges S e ↔ ∃ x ∈ range γ,
      x ∈ D.star (e (S.left i)) ∧ x ∈ D.star (e (S.right i)) := by
  simp [curveEdges]

variable (nerve : S.Nerve (D.star ∘ e))
    (valence : ∀ i, (D.star i ∩ range γ).Nonempty → ∃ a b : D.V, a ≠ b ∧ ∀ j,
      (i ≠ j ∧ ∃ x ∈ range γ, x ∈ D.star i ∧ x ∈ D.star j) ↔ j = a ∨ j = b)
include nerve valence

theorem edge_degree_at (v : Fin S.v) (meet : (D.star (e v) ∩ range γ).Nonempty) :
    ((D.curveEdges S e).filter (fun i => S.left i = v ∨ S.right i = v)).card = 2 := by
  classical
  obtain ⟨a,b,ne,ab⟩ := valence _ meet
  let other (i : Fin S.e) := if S.left i = v then S.right i else S.left i
  have ends (i) (hi : S.left i = v ∨ S.right i = v) : S.Ends i v (other i) := by
    by_cases l : S.left i = v
    · exact Or.inl ⟨l,(if_pos l).symm⟩
    exact Or.inr ⟨(if_neg l).symm,hi.resolve_left l⟩
  refine Eq.trans ?_ (Finset.card_pair ne)
  apply Finset.card_bij (fun i _ => e (other i))
  · intro i hi
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp hi
    obtain ⟨x,hx,hl,hr⟩ := (D.mem_curveEdges S e i).mp h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    apply (ab _).mp
    rcases ends i hv with ⟨l,r⟩ | ⟨l,r⟩
    · rw [← l,← r]
      exact ⟨e.injective.ne (nerve.distinct i),x,hx,hl,hr⟩
    rw [← l,← r]
    exact ⟨e.injective.ne (nerve.distinct i).symm,x,hx,hr,hl⟩
  · intro i hi j hj eq
    have t := ends i (Finset.mem_filter.mp hi).2
    rw [e.injective eq] at t
    exact nerve.unique t (ends j (Finset.mem_filter.mp hj).2)
  intro j hj
  obtain ⟨w,rfl⟩ := e.surjective j
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  obtain ⟨diff,x,hx,hv,hw⟩ := (ab _).mpr hj
  have vw : v ≠ w := fun h => diff (congrArg e h)
  obtain ⟨i,hi⟩ := ((nerve.pairs v w).mp ⟨x,hv,hw⟩).resolve_left vw
  rcases hi with ⟨l,r⟩ | ⟨l,r⟩
  · refine ⟨i,Finset.mem_filter.mpr ⟨(D.mem_curveEdges S e i).mpr ?_,Or.inl l⟩,?_⟩
    · rw [l,r]
      exact ⟨x,hx,hv,hw⟩
    simp [other,l,r]
  refine ⟨i,Finset.mem_filter.mpr ⟨(D.mem_curveEdges S e i).mpr ?_,Or.inr r⟩,?_⟩
  · rw [l,r]
    exact ⟨x,hx,hw,hv⟩
  simp [other,l,vw.symm]

theorem edge_degree : ∀ v,
    ((D.curveEdges S e).filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
    ((D.curveEdges S e).filter (fun i => S.left i = v ∨ S.right i = v)).card = 2 := by
  intro v
  by_cases meet : (D.star (e v) ∩ range γ).Nonempty
  · exact Or.inr (D.edge_degree_at S e nerve valence v meet)
  left
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨h,hv⟩ := Finset.mem_filter.mp hi
  obtain ⟨x,hx,hl,hr⟩ := (D.mem_curveEdges S e i).mp h
  apply meet
  refine ⟨x,?_,hx⟩
  rcases hv with rfl | rfl
  · exact hl
  exact hr

theorem curveEdges_nonempty : (D.curveEdges S e).Nonempty := by
  obtain ⟨i,hi⟩ := D.K.star_exists D.e (γ 0)
  obtain ⟨v,rfl⟩ := e.surjective i
  have deg := D.edge_degree_at S e nerve valence v ⟨γ 0,hi,mem_range_self _⟩
  exact (Finset.card_pos.mp (deg.symm ▸ (by decide : 0 < (2 : ℕ)))).mono
    (Finset.filter_subset _ _)

end
end WeakSakuma.FlatLoop
end
end

/-! ## CircleSide -/
section

/-!
# Coordinates on one side of a vertex of a simplicial circle

On a connected piece of the open star missing the vertex, the other
positive coordinate is constant in index. For a fixed second index,
positivity and strict deficit of the sum of the two coordinates give
an open separation if the index changes.
-/

@[expose] public section
namespace WeakSakuma
open Set Function

theorem circle_coords {V : Type} [Fintype V] (u : T → V → ℝ)
    (total : ∀ s, ∑ i, u s i = 1)
    (small : ∀ s, ({i | u s i ≠ 0} : Set V).ncard ≤ 2) {t : T} {i j : V}
    (ne : j ≠ i) (hi : 0 < u t i) (hj : 0 < u t j) :
    u t j = 1 - u t i ∧ ∀ k, k ≠ i → k ≠ j → u t k = 0 := by
  have zero (k : V) (ki : k ≠ i) (kj : k ≠ j) : u t k = 0 := by
    by_contra nk
    have inc : ({k,i,j} : Set V) ⊆ {l | u t l ≠ 0} := by
      rintro l (rfl | rfl | rfl)
      · exact nk
      · exact hi.ne'
      exact hj.ne'
    have le := (Set.ncard_le_ncard inc).trans (small t)
    rw [Set.ncard_insert_of_notMem (by simp [ki,kj]),Set.ncard_pair ne.symm] at le
    norm_num at le
  have eq := total t
  rw [Fintype.sum_eq_add i j ne.symm (fun k h => zero k h.1 h.2)] at eq
  exact ⟨by linarith,zero⟩

theorem circle_side {V : Type} [Fintype V] (u : T → V → ℝ)
    (cu : Continuous u) (inj : Injective u) (nn : ∀ s i, 0 ≤ u s i)
    (total : ∀ s, ∑ i, u s i = 1)
    (small : ∀ s, ({i | u s i ≠ 0} : Set V).ncard ≤ 2)
    (i : V) (s : T) (one : u s i = 1) {U : Set T} (conn : IsPreconnected U)
    (ne : U.Nonempty) (off : s ∉ U) (pos : ∀ t ∈ U, 0 < u t i) :
    ∃ j, j ≠ i ∧ ∀ t ∈ U, 0 < u t j := by
  have zero (k : V) (ki : k ≠ i) : u s k = 0 := by
    by_contra nz
    have p := lt_of_le_of_ne (nn s k) (Ne.symm nz)
    have q : 0 < u s i := by rw [one]; exact one_pos
    have eq := (circle_coords u total small ki q p).1
    linarith
  have other (t) (ht : t ∈ U) : ∃ j, j ≠ i ∧ 0 < u t j := by
    by_contra! no
    have z (k : V) (ki : k ≠ i) : u t k = 0 := (no k ki).antisymm (nn t k)
    have e : t = s := by
      apply inj
      funext k
      by_cases ki : k = i
      · subst k
        rw [one,← Fintype.sum_eq_single i z,total t]
      rw [z k ki,zero k ki]
    exact off (e ▸ ht)
  obtain ⟨a,ha⟩ := ne
  obtain ⟨j,ji,hj⟩ := other a ha
  refine ⟨j,ji,?_⟩
  let P := {t | 0 < u t j}
  let Q := {t | u t i + u t j < 1}
  have c (k : V) : Continuous fun t => u t k := (continuous_apply k).comp cu
  have op : IsOpen P := isOpen_lt continuous_const (c j)
  have oq : IsOpen Q := isOpen_lt ((c i).add (c j)) continuous_const
  have cov : U ⊆ P ∪ Q := by
    intro t ht
    by_cases h : 0 < u t j
    · exact Or.inl h
    obtain ⟨k,ki,hk⟩ := other t ht
    have eq := (circle_coords u total small ki (pos t ht) hk).1
    exact Or.inr (show u t i + u t j < 1 from by linarith [le_of_not_gt h])
  intro t ht
  by_contra n
  have q : t ∈ Q := (cov ht).resolve_left n
  obtain ⟨v,hv,hp,hq⟩ := conn P Q op oq cov ⟨a,ha,hj⟩ ⟨t,ht,q⟩
  have eq := (circle_coords u total small ji (pos v hv) hp).1
  change u v i + u v j < 1 at hq
  linarith

end WeakSakuma
end
end

/-! ## CircleNeighbors -/
section

/-!
# The two neighbors of a vertex of a polygonal circle

Cut a small coordinate neighborhood into the two open arcs beside the
vertex. Each arc uses a single other vertex. The arcs attain a common
value of the original vertex coordinate by the intermediate value
theorem, so injectivity forces their other vertices to be different.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

private structure CircleBranch (s : T) (U A : Set T) : Prop where
  inside : A ⊆ U
  nonempty : A.Nonempty
  conn : IsPreconnected A
  off : s ∉ A
  approaches : s ∈ closure A

private theorem circle_split {s : T} {U : Set T} (near : U ∈ 𝓝 s) :
    ∃ A B : Set T, CircleBranch s U A ∧ CircleBranch s U B ∧ Disjoint A B ∧
      {t | t = s ∨ t ∈ A ∨ t ∈ B} ∈ 𝓝 s := by
  obtain ⟨c,hs⟩ := ExteriorBoundary.angle s
  have tgt := c.map_source hs
  have cont := c.symm.continuousAt tgt
  have d : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c s) :=
    inter_mem (c.open_target.mem_nhds tgt) (cont (by rwa [c.left_inv hs]))
  obtain ⟨a,b,⟨l,r⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp d
  have arc (u v : ℝ) (sub : Ioo u v ⊆ Ioo a b) (lt : u < v)
      (cl : c s ∈ Icc u v) (off : c s ∉ Ioo u v) :
      CircleBranch s U (c.symm '' Ioo u v) := by
    have into : Ioo u v ⊆ c.target := fun _ ht => (inc (sub ht)).1
    have ne : (Ioo u v).Nonempty := exists_between lt
    refine ⟨image_subset_iff.mpr (fun _ ht => (inc (sub ht)).2),ne.image _,
      isPreconnected_Ioo.image _ (c.continuousOn_symm.mono into),?_,?_⟩
    · rintro ⟨w,hw,eq⟩
      apply off
      rwa [← eq,c.right_inv (into hw)]
    have m : c s ∈ closure (Ioo u v) := by rwa [closure_Ioo lt.ne]
    exact (c.left_inv hs) ▸ cont.continuousWithinAt.mem_closure_image m
  have left : Ioo a (c s) ⊆ Ioo a b := Ioo_subset_Ioo_right r.le
  have right : Ioo (c s) b ⊆ Ioo a b := Ioo_subset_Ioo_left l.le
  refine ⟨_,_,arc _ _ left l ⟨l.le,le_rfl⟩ (fun h => lt_irrefl _ h.2),
    arc _ _ right r ⟨le_rfl,r.le⟩ (fun h => lt_irrefl _ h.1),?_,?_⟩
  · refine disjoint_image_image (fun u hu v hv eq => ?_)
    exact (hu.2.trans hv.1).ne (c.symm.injOn (inc (left hu)).1 (inc (right hv)).1 eq)
  have nb := c.symm.image_mem_nhds tgt (isOpen_Ioo.mem_nhds ⟨l,r⟩)
  rw [c.left_inv hs] at nb
  apply mem_of_superset nb
  rintro _ ⟨u,hu,rfl⟩
  rcases lt_trichotomy u (c s) with h|h|h
  · exact .inr (.inl ⟨u,⟨hu.1,h⟩,rfl⟩)
  · exact .inl (by rw [h,c.left_inv hs])
  exact .inr (.inr ⟨u,⟨h,hu.2⟩,rfl⟩)

private theorem CircleBranch.cross {s : T} {U A : Set T} (a : CircleBranch s U A)
    {f : T → ℝ} (c : Continuous f) {x : T} (hx : x ∈ A) {v : ℝ}
    (lo : f x ≤ v) (hi : v < f s) : ∃ y ∈ A, f y = v := by
  have conn : IsPreconnected (insert s A) := a.conn.subset_closure (subset_insert _ _)
    (insert_subset a.approaches subset_closure)
  obtain ⟨y,hy,e⟩ := conn.intermediate_value (mem_insert_of_mem s hx) (mem_insert s A)
    c.continuousOn ⟨lo,hi.le⟩
  exact ⟨y,(mem_insert_iff.mp hy).resolve_left (fun h => hi.ne (e.symm.trans (congrArg f h))),e⟩

theorem circle_neighbors {V : Type} [Fintype V] (u : T → V → ℝ)
    (cu : Continuous u) (inj : Injective u) (nn : ∀ s i, 0 ≤ u s i)
    (total : ∀ s, ∑ i, u s i = 1)
    (small : ∀ s, ({i | u s i ≠ 0} : Set V).ncard ≤ 2)
    (i : V) (s : T) (one : u s i = 1) :
    ∃ a b : V, a ≠ b ∧ ∀ j,
      (∀ W ∈ 𝓝 s, ∃ t ∈ W, j ≠ i ∧ 0 < u t i ∧ 0 < u t j) ↔ j = a ∨ j = b := by
  let U := {t | 0 < u t i}
  have c : Continuous fun t => u t i := (continuous_apply i).comp cu
  have near : U ∈ 𝓝 s := (isOpen_lt continuous_const c).mem_nhds (by
    change 0 < u s i
    rw [one]
    exact one_pos)
  obtain ⟨A,B,left,right,sep,nb⟩ := circle_split near
  obtain ⟨a,ai,pa⟩ := circle_side u cu inj nn total small i s one
    left.conn left.nonempty left.off (fun _ ht => left.inside ht)
  obtain ⟨b,bi,pb⟩ := circle_side u cu inj nn total small i s one
    right.conn right.nonempty right.off (fun _ ht => right.inside ht)
  have diff : a ≠ b := by
    rintro rfl
    obtain ⟨x,hx⟩ := left.nonempty
    obtain ⟨y,hy⟩ := right.nonempty
    have lx : u x i < 1 := sub_pos.mp
      ((pa _ hx).trans_eq (circle_coords u total small ai (left.inside hx) (pa _ hx)).1)
    have ly : u y i < 1 := sub_pos.mp
      ((pb _ hy).trans_eq (circle_coords u total small ai (right.inside hy) (pb _ hy)).1)
    have hi : max (u x i) (u y i) < u s i := by rw [one]; exact max_lt lx ly
    obtain ⟨p,hp,ep⟩ := left.cross c hx (le_max_left _ _) hi
    obtain ⟨q,hq,eq⟩ := right.cross c hy (le_max_right _ _) hi
    have pq : u p i = u q i := ep.trans eq.symm
    obtain ⟨ap,zp⟩ := circle_coords u total small ai (left.inside hp) (pa _ hp)
    obtain ⟨aq,zq⟩ := circle_coords u total small ai (right.inside hq) (pb _ hq)
    have same : p = q := by
      apply inj
      funext k
      by_cases ki : k = i
      · exact ki.symm ▸ pq
      by_cases ka : k = a
      · rw [ka,ap,aq,pq]
      rw [zp _ ki ka,zq _ ki ka]
    exact disjoint_left.mp sep hp (same.symm ▸ hq)
  refine ⟨a,b,diff,fun j => ?_⟩
  constructor
  · intro visits
    obtain ⟨t,ht,ji,pi,pj⟩ := visits _ nb
    rcases ht with eq|hl|hr
    · subst t
      have v := (circle_coords u total small ji pi pj).1
      rw [one,sub_self] at v
      exact (pj.ne' v).elim
    · exact Or.inl (by_contra fun ne =>
        pj.ne' ((circle_coords u total small ai pi (pa _ hl)).2 _ ji ne))
    exact Or.inr (by_contra fun ne =>
      pj.ne' ((circle_coords u total small bi pi (pb _ hr)).2 _ ji ne))
  rintro (rfl|rfl) W hw
  · obtain ⟨t,ht,h⟩ := mem_closure_iff_nhds.mp left.approaches W hw
    exact ⟨t,ht,ai,left.inside h,pa _ h⟩
  obtain ⟨t,ht,h⟩ := mem_closure_iff_nhds.mp right.approaches W hw
  exact ⟨t,ht,bi,right.inside h,pb _ h⟩

end
end WeakSakuma
end
end

/-! ## CircleGraph -/
section

/-!
# The simple graph of the marked circle

A simplex on the marked circle contains all of its faces. Consequently
every incident edge can be detected in arbitrarily small neighborhoods
of its vertex. The two local branches of the circle therefore determine
the full neighbor set.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)
open Filter Tower
def neighbor (i j : D.V) : Prop :=
  i ≠ j ∧ ∃ x ∈ range γ, x ∈ D.star i ∧ x ∈ D.star j

def curveCoord (s : T) := (D.e.symm (γ s)).val

theorem curveCoord_embedding (em : IsClosedEmbedding γ) : IsEmbedding D.curveCoord :=
  IsEmbedding.subtypeVal.comp (D.e.symm.isEmbedding.comp em.isEmbedding)

theorem curveCoord_mem (s : T) : D.curveCoord s ∈ D.K.points :=
  (D.e.symm (γ s)).property

theorem curveCoord_small (s : T) : ({i | D.curveCoord s i ≠ 0} : Set D.V).ncard ≤ 2 :=
  D.mdim (D.e.symm (γ s)) (by rw [D.e.apply_symm_apply]; exact mem_range_self _)

theorem curve_face (s : T) (u : D.V → ℝ) (hu : u ∈ D.K.points)
    (sub : ∀ i, D.curveCoord s i = 0 → u i = 0) : ∃ t, D.curveCoord t = u := by
  let y : ↥D.K.points := ⟨u,hu⟩
  obtain ⟨W,hw⟩ := D.marked
  have supp := (hw (D.e.symm (γ s))).mp (by rw [D.e.apply_symm_apply]; exact mem_range_self _)
  obtain ⟨t,e⟩ := (hw y).mpr fun i hi => supp i (mt (sub i) hi)
  refine ⟨t,?_⟩
  unfold curveCoord
  rw [e,D.e.symm_apply_apply]

theorem curve_vertex (i : D.V) (mem : (D.star i ∩ range γ).Nonempty) :
    ∃ s, D.curveCoord s i = 1 ∧ ∀ j, j ≠ i → D.curveCoord s j = 0 := by
  classical
  obtain ⟨_,hx,t,rfl⟩ := mem
  have p : 0 < D.curveCoord t i := hx
  obtain ⟨s,e⟩ := D.curve_face t _ (D.K.vertex_mem (D.curveCoord_mem t) p.ne')
    (fun j h => ite_eq_right (fun e : j = i => p.ne' (e ▸ h)))
  exact ⟨s,by rw [e]; exact if_pos rfl,fun j n => by rw [e]; exact if_neg n⟩

theorem neighbor_iff_near (em : IsClosedEmbedding γ) {i : D.V} {s : T}
    (off : ∀ k, k ≠ i → D.curveCoord s k = 0) (j : D.V) :
    D.neighbor i j ↔ ∀ W ∈ 𝓝 s, ∃ t ∈ W, j ≠ i ∧
      0 < D.curveCoord t i ∧ 0 < D.curveCoord t j := by
  constructor
  · rintro ⟨n,_,⟨z,rfl⟩,hi,hj⟩ W hw
    have pi : 0 < D.curveCoord z i := hi
    have pj : 0 < D.curveCoord z j := hj
    rw [(D.curveCoord_embedding em).isInducing.nhds_eq_comap,mem_comap] at hw
    obtain ⟨U,hu,sub⟩ := hw
    obtain ⟨y,hy,m,keep⟩ := D.K.near_face (D.curveCoord_mem s) (D.curveCoord_mem z)
      (fun k h => off k (fun e => pi.ne' (e ▸ h))) hu
    obtain ⟨t,e⟩ := D.curve_face z y m fun k => (keep k).mpr
    have pos (k) (p : 0 < D.curveCoord z k) : 0 < y k :=
      lt_of_le_of_ne (D.K.nonneg _ m k) (fun h => p.ne' ((keep k).mp h.symm))
    refine ⟨t,sub (show D.curveCoord t ∈ U from e.symm ▸ hy),n.symm,?_⟩
    rw [e]
    exact ⟨pos i pi,pos j pj⟩
  intro h
  obtain ⟨t,_,n,hi,hj⟩ := h univ univ_mem
  exact ⟨n.symm,γ t,mem_range_self _,hi,hj⟩

theorem valence
    (em : IsClosedEmbedding γ) (i : D.V) (mem : (D.star i ∩ range γ).Nonempty) :
    ∃ a b : D.V, a ≠ b ∧ ∀ j, D.neighbor i j ↔ j = a ∨ j = b := by
  obtain ⟨s,one,off⟩ := D.curve_vertex i mem
  have e := D.curveCoord_embedding em
  obtain ⟨a,b,ne,localBranches⟩ := circle_neighbors D.curveCoord e.continuous e.injective
    (fun t => D.K.nonneg _ (D.curveCoord_mem t)) (fun t => D.K.total _ (D.curveCoord_mem t))
    D.curveCoord_small i s one
  exact ⟨a,b,ne,fun j => (D.neighbor_iff_near em off j).trans (localBranches j)⟩

end
end WeakSakuma.FlatLoop
end
end

/-! ## JoinedSkeleton -/
section

/-! Exactness of the nerve is invariant under relabeling the vertices. -/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {X V I : Type}

theorem CoversExact.reindex {U : V → Set X} (h : CoversExact U) (e : I ≃ V) :
    CoversExact (U ∘ e) := by
  intro k diag cycle
  let f := fun i j => k (e.symm i) (e.symm j)
  have cf (i j l : V) (meet : (U i ∩ U j ∩ U l).Nonempty) :
      f i j + f j l = f i l :=
    cycle (e.symm i) (e.symm j) (e.symm l) (by simpa using meet)
  obtain ⟨b,hb⟩ := h f (fun i => diag _) cf
  refine ⟨b ∘ e,fun i j meet => ?_⟩
  simpa [f] using hb (e i) (e j) meet

namespace Skeleton.Nerve
variable {S : Skeleton}

theorem exact_of_equiv {U : V → Set X} (e : Fin S.v ≃ V)
    (h : S.Nerve (U ∘ e)) (ex : CoversExact U) : S.AllExact :=
  S.nerve_exact _ h (ex.reindex e)

end Skeleton.Nerve
end
end WeakSakuma.Terminal
end
end

/-! ## FaceChain -/
section

end

/-! ## EdgeTrace -/
section

/-!
# Realizing the marked cycle in a triangulated space

The trace of a marked edge is its entire closed simplex. Points of
the curve with two nonzero coordinates lie on the corresponding edge.
A point with a single nonzero coordinate is covered by either of its
two incident marked edges.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)
variable (S : Terminal.Skeleton) (e : Fin S.v ≃ D.V)

def traceEdge (i : Fin S.e) : Set X :=
  {x | ∀ v, (D.e.symm x).val v ≠ 0 → v = e (S.left i) ∨ v = e (S.right i)}

theorem trace_subset {i : Fin S.e} (hi : i ∈ D.curveEdges S e) :
    D.traceEdge S e i ⊆ range γ := by
  obtain ⟨y,hy,l,r⟩ := (D.mem_curveEdges S e i).mp hi
  obtain ⟨W,hw⟩ := D.marked
  have supp := (hw (D.e.symm y)).mp (by rwa [D.e.apply_symm_apply])
  intro x hx
  rw [← D.e.apply_symm_apply x,hw]
  intro v hv
  rcases hx v hv with a|a
  · rw [a]
    exact supp _ (show 0 < (D.e.symm y).val (e (S.left i)) from l).ne'
  rw [a]
  exact supp _ (show 0 < (D.e.symm y).val (e (S.right i)) from r).ne'

theorem edge_trace (nerve : S.Nerve (D.star ∘ e)) (em : IsClosedEmbedding γ) :
    range γ = ⋃ i ∈ D.curveEdges S e, D.traceEdge S e i := by
  refine subset_antisymm ?_ (iUnion₂_subset fun _ hi => D.trace_subset S e hi)
  rintro _ ⟨s,rfl⟩
  obtain ⟨v,hv⟩ := D.K.star_exists D.e (γ s)
  obtain ⟨a,rfl⟩ := e.surjective v
  have pa : 0 < D.curveCoord s (e a) := hv
  by_cases sec : ∃ b, b ≠ a ∧ 0 < D.curveCoord s (e b)
  · obtain ⟨b,ne,pb⟩ := sec
    have cover (v) (p : D.curveCoord s v ≠ 0) : v = e a ∨ v = e b := by
      have z := (circle_coords D.curveCoord (fun t => D.K.total _ (D.curveCoord_mem t))
        D.curveCoord_small (e.injective.ne ne) pa pb).2
      exact or_iff_not_imp_left.mpr fun va => by_contra fun vb => p (z _ va vb)
    obtain ⟨i,h⟩ := ((nerve.pairs a b).mp ⟨γ s,pa,pb⟩).resolve_left ne.symm
    refine mem_iUnion₂.mpr ⟨i,?_,?_⟩
    · apply (D.mem_curveEdges S e i).mpr
      rcases h with ⟨l,r⟩|⟨l,r⟩
      · rw [l,r]
        exact ⟨_,mem_range_self s,pa,pb⟩
      rw [l,r]
      exact ⟨_,mem_range_self s,pb,pa⟩
    intro v p
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
      exact cover v p
    rw [l,r]
    exact (cover v p).symm
  have degree := D.edge_degree_at S e nerve (D.valence em) a ⟨γ s,hv,mem_range_self s⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (degree.symm ▸ (by decide : 0 < (2:ℕ)))
  obtain ⟨m,touch⟩ := Finset.mem_filter.mp hi
  refine mem_iUnion₂.mpr ⟨i,m,?_⟩
  intro v p
  obtain ⟨b,rfl⟩ := e.surjective v
  have eq : b = a := by_contra fun n =>
    sec ⟨b,n,lt_of_le_of_ne (D.K.nonneg _ (D.curveCoord_mem s) _) (Ne.symm p)⟩
  exact touch.imp (fun l => congrArg e (eq.trans l.symm)) (fun r => congrArg e (eq.trans r.symm))

end
end WeakSakuma.FlatLoop
end
end

/-! ## SimpleCycle -/
section

/-!
# The marked edges form a single mod-two cycle

Any nontrivial partition into two families of edges splits the curve
into two closed sets. Connectedness forces the two families to share
a vertex. At that vertex each family uses exactly one incident edge.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)
variable (S : Terminal.Skeleton) (e : Fin S.v ≃ D.V)

theorem trace_closed (i : Fin S.e) : IsClosed (D.traceEdge S e i) := by
  let U := {v : D.V | v ≠ e (S.left i) ∧ v ≠ e (S.right i)}
  have eq : D.traceEdge S e i = ⋂ v ∈ U, {x | (D.e.symm x).val v = 0} := by
    ext x
    constructor
    · intro h
      exact mem_iInter₂.mpr fun v hv => by_contra fun n =>
        (h v n).elim hv.1 hv.2
    intro h v hv
    exact or_iff_not_imp_left.mpr fun l => by_contra fun r =>
      hv (mem_iInter₂.mp h v ⟨l,r⟩)
  rw [eq]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp D.e.symm.continuous.subtype_val) continuous_const

theorem trace_hit {i : Fin S.e} (hi : i ∈ D.curveEdges S e) :
    (range γ ∩ D.traceEdge S e i).Nonempty := by
  obtain ⟨x,hx,l,_⟩ := (D.mem_curveEdges S e i).mp hi
  obtain ⟨s,_,off⟩ := D.curve_vertex _ ⟨x,l,hx⟩
  exact ⟨γ s,mem_range_self _,fun v hv =>
    Or.inl (by_contra fun ne => hv (off v ne))⟩

theorem edge_partition (nerve : S.Nerve (D.star ∘ e)) (em : IsClosedEmbedding γ)
    {A : Finset (Fin S.e)} (ne : A.Nonempty) (strict : A ⊂ D.curveEdges S e) :
    ∃ v, (A.filter (fun i => S.left i = v ∨ S.right i = v)).card = 1 := by
  let B := D.curveEdges S e \ A
  let trace (C : Finset (Fin S.e)) := ⋃ i ∈ C, D.traceEdge S e i
  have closed (C) : IsClosed (trace C) := isClosed_biUnion_finset fun i _ => D.trace_closed S e i
  have cover : range γ ⊆ trace A ∪ trace B := by
    rw [D.edge_trace S e nerve em]
    refine iUnion₂_subset fun i hi x hx => ?_
    by_cases h : i ∈ A
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,h,hx⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,h⟩,hx⟩)
  have meetA : (range γ ∩ trace A).Nonempty := by
    obtain ⟨i,hi⟩ := ne
    obtain ⟨x,hx,hit⟩ := D.trace_hit S e (strict.1 hi)
    exact ⟨x,hx,mem_iUnion₂.mpr ⟨i,hi,hit⟩⟩
  have meetB : (range γ ∩ trace B).Nonempty := by
    obtain ⟨j,hj,nj⟩ := Finset.exists_of_ssubset strict
    obtain ⟨x,hx,hit⟩ := D.trace_hit S e hj
    exact ⟨x,hx,mem_iUnion₂.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj,nj⟩,hit⟩⟩
  obtain ⟨x,_,a,b⟩ := isPreconnected_closed_iff.mp (isPreconnected_range em.continuous)
    _ _ (closed A) (closed B) cover meetA meetB
  obtain ⟨i,ai,u⟩ := mem_iUnion₂.mp a
  obtain ⟨j,bj,w⟩ := mem_iUnion₂.mp b
  obtain ⟨mj,nj⟩ := Finset.mem_sdiff.mp bj
  obtain ⟨v,hv⟩ := D.K.star_exists D.e x
  obtain ⟨k,rfl⟩ := e.surjective v
  have p : (D.e.symm x).val (e k) ≠ 0 := (show 0 < (D.e.symm x).val (e k) from hv).ne'
  let inc (a) := S.left a = k ∨ S.right a = k
  have left : inc i := (u (e k) p).imp (fun eq => e.injective eq.symm) (fun eq => e.injective eq.symm)
  have right : inc j := (w (e k) p).imp (fun eq => e.injective eq.symm) (fun eq => e.injective eq.symm)
  refine ⟨k,?_⟩
  have pos : 0 < (A.filter inc).card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨ai,left⟩⟩
  have lt : (A.filter inc).card < ((D.curveEdges S e).filter inc).card := by
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset_filter inc strict.1)).mpr
      ⟨j,Finset.mem_filter.mpr ⟨mj,right⟩,fun h => nj (Finset.mem_filter.mp h).1⟩
  have degree := D.edge_degree S e nerve (D.valence em) k
  unfold inc at pos lt
  omega

theorem simple_cycle (nerve : S.Nerve (D.star ∘ e)) (em : IsClosedEmbedding γ)
    {A : Finset (Fin S.e)} (sub : A ⊆ D.curveEdges S e)
    (ev : ∀ v, Even (A.filter (fun i => S.left i = v ∨ S.right i = v)).card) :
    A = ∅ ∨ A = D.curveEdges S e := by
  refine or_iff_not_imp_left.mpr fun ne => by_contra fun h => ?_
  obtain ⟨v,one⟩ := D.edge_partition S e nerve em (Finset.nonempty_iff_ne_empty.mpr ne)
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub,h⟩)
  have bad := Nat.even_iff.mp (ev v)
  rw [one] at bad
  exact (by decide : 1 % 2 ≠ (0 : ℕ)) bad

end
end WeakSakuma.FlatLoop
end
end

/-! ## ChartPatch -/
section

/-!
# Small chart patches and interior points at the terminal level
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Radial Metric
noncomputable section

theorem chart_ball {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    {p : X} (e : OpenPartialHomeomorph X Y) (src : p ∈ e.source)
    {U : Set X} (u : U ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ ball (e p) r ⊆ e.target ∧
      e.symm '' ball (e p) r ∈ 𝓝 p ∧ e.symm '' ball (e p) r ⊆ U := by
  have h := e.image_mem_nhds src (inter_mem (e.open_source.mem_nhds src) u)
  rw [e.image_source_inter_eq'] at h
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  have near := e.symm.image_mem_nhds (e.map_source src) (ball_mem_nhds _ hr)
  rw [e.left_inv src] at near
  exact ⟨r,hr,sub.trans inter_subset_left,near,image_subset_iff.mpr (sub.trans inter_subset_right)⟩

theorem puncture_patch {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    (e : OpenPartialHomeomorph X Y) (p : X) (src : p ∈ e.source)
    (U : Set X) (u : U ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ ∃ r : ℝ, 0 < r ∧
      Nonempty (↥(ball (e p) r \ {e p}) ≃ₜ ↥(W \ {p})) := by
  obtain ⟨r,hr,sub,near,small⟩ := chart_ball e src u
  refine ⟨_,near,small,r,hr,⟨e.symm.homeomorphOfImageSubsetSource (sdiff_subset.trans sub) ?_⟩⟩
  rw [(e.symm.injOn.mono sub).image_sdiff_subset (singleton_subset_iff.mpr (mem_ball_self hr)),
    image_singleton,e.left_inv src]

namespace Presentation.Rise
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
  (H : P.Rise f)

theorem interior_near (charts : HasBoundaryCharts H.interiorSetᶜ)
    {x : H.B.X} {U : Set H.B.X} (u : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ∈ H.interiorSet := by
  by_cases inside : x ∈ H.interiorSet
  · exact ⟨x,mem_of_mem_nhds u,inside⟩
  obtain ⟨e,src,base⟩ := charts x inside
  have clos := Frontier.Sector.closure_cap (e x) 1 (mem_ball_self one_pos)
  obtain ⟨_,⟨y,⟨hy,yu⟩,rfl⟩,_,pos⟩ := mem_closure_iff_nhds.mp clos _
    (e.image_mem_nhds src (inter_mem (e.open_source.mem_nhds src) u))
  exact ⟨y,yu,by_contra fun bad => (show 0 < (e y).val.2 from pos).ne' ((base y hy).mp bad)⟩

theorem projection_open (cf : Continuous F) {x : H.B.X} (hx : x ∈ H.interiorSet)
    {U : Set H.B.X} (u : U ∈ 𝓝 x) :
    (P.e ∘ H.r.q) '' U ∈ 𝓝 ((P.e ∘ H.r.q) x) := by
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx
  rw [eq]
  exact e.image_mem_nhds src u

end Presentation.Rise
end
end WeakSakuma
end
end

/-! ## TetraStar -/
section

/-!
# Stars of triangles in the terminal triangulation

The possible fourth vertices are exactly the additional stars meeting
the common intersection of the three stars. Affine projection evaluates
a signed height as the barycentric average of the vertex heights.
-/

@[expose] public section
namespace WeakSakuma
open Set

theorem triangle_normal {V : Type} (v : V → R3) (S : Set V) (h : S.ncard = 3) :
    ∃ (L : R3 →ₗ[ℝ] ℝ) (c : ℝ), L ≠ 0 ∧ ∀ i ∈ S, L (v i) = c := by
  obtain ⟨i,j,k,_,_,_,rfl⟩ := ncard_eq_three.mp h
  obtain ⟨p,hp⟩ := PlaneTest.contains (v i) (v j - v i) (v k - v i)
  refine ⟨p.L,p.c,p.ne,?_⟩
  intro a ha
  apply sub_eq_zero.mp
  change p.eval (v a) = 0
  simp only [mem_insert_iff,mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl
  · simpa using hp 0 0
  · simpa using hp 1 0
  simpa using hp 0 1

end WeakSakuma

namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

def extra (x : H.B.X) : Set D.V :=
  {i | x ∉ D.star i ∧ ∃ y ∈ D.star i, ∀ j, x ∈ D.star j → y ∈ D.star j}

theorem in_star_iff (x : H.B.X) (i : D.V) :
    x ∈ D.star i ↔ (D.e.symm x).val i ≠ 0 :=
  D.asLoop.in_star_iff x i

theorem mark_bd {W : Set D.V} {B : Set H.B.X}
    (bd : ∀ x, D.e x ∈ B ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (x : H.B.X) :
    x ∈ B ↔ {i | x ∈ D.star i} ⊆ W := by
  have h := bd (D.e.symm x)
  rw [D.e.apply_symm_apply] at h
  rw [h]
  exact ⟨fun a i hi => a i ((D.in_star_iff x i).mp hi),
    fun a i hi => a ((D.in_star_iff x i).mpr hi)⟩

theorem fourth {x y : H.B.X} (card : {i | x ∈ D.star i}.ncard = 3)
    (sub : ∀ j, x ∈ D.star j → y ∈ D.star j)
    {i : D.V} (missing : x ∉ D.star i) (hit : y ∈ D.star i) :
    {j | y ∈ D.star j} = insert i {j | x ∈ D.star j} := by
  symm
  refine eq_of_subset_of_ncard_le ?_ ?_
  · exact insert_subset_iff.mpr ⟨hit,fun ⦃j⦄ => sub j⟩
  rw [ncard_insert_of_notMem (show i ∉ {j | x ∈ D.star j} from missing),card,
    show {j | y ∈ D.star j} = {j | (D.e.symm y).val j ≠ 0} from Set.ext (D.in_star_iff y)]
  exact D.dim _

theorem stars_near (x : H.B.X) :
    {y | ∀ i, x ∈ D.star i → y ∈ D.star i} ∈ 𝓝 x := by
  change ∀ᶠ y in 𝓝 x, ∀ i, x ∈ D.star i → y ∈ D.star i
  apply eventually_all.mpr
  intro i
  by_cases h : x ∈ D.star i
  · have g : ∀ᶠ y in 𝓝 x, y ∈ D.star i := (D.K.star_open D.e i).mem_nhds h
    exact g.mono (fun _ hy _ => hy)
  exact Eventually.of_forall (fun _ a => (h a).elim)

variable {v : D.V → R3} {x : H.B.X} {L : R3 →ₗ[ℝ] ℝ} {c : ℝ}

theorem projected_height
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (L : R3 →ₗ[ℝ] ℝ) (c : ℝ) (y : H.B.X) :
    L (P.e (H.r.q y)) - c = ∑ i, (D.e.symm y).val i * (L (v i) - c) := by
  have eq := aff (D.e.symm y)
  rw [D.e.apply_symm_apply] at eq
  rw [eq,map_sum]
  simp only [map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    D.K.total _ (D.e.symm y).property,one_mul]

theorem triangle_height
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (flat : ∀ i, x ∈ D.star i → L (v i) = c) :
    L (P.e (H.r.q x)) = c := by
  apply sub_eq_zero.mp
  rw [D.projected_height aff L c x]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : (D.e.symm x).val i = 0
  · rw [hi,zero_mul]
  rw [flat i ((D.in_star_iff x i).mpr hi),sub_self,mul_zero]

/-- An open projection at an interior point reaches positive heights.
One of the additional vertices consequently has positive height. -/
theorem extra_direction (cf : Continuous F) (hx : x ∈ H.interiorSet)
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (nz : L ≠ 0) (flat : ∀ i, x ∈ D.star i → L (v i) = c) :
    ∃ i ∈ D.extra x, c < L (v i) := by
  have near := (L.isOpenMap_of_finiteDimensional (LinearMap.surjective_iff_ne_zero.mpr nz)).image_mem_nhds
    (H.projection_open cf hx (D.stars_near x))
  erw [D.triangle_height aff flat] at near
  obtain ⟨_,pos,_,⟨y,hy,rfl⟩,rfl⟩ := (eventually_mem_set.mpr near).exists_gt
  have h : 0 < L (P.e (H.r.q y)) - c := sub_pos.mpr pos
  rw [D.projected_height aff L c y,← Finset.sum_const_zero (s := Finset.univ (α := D.V))] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt h
  have m := D.K.nonneg _ (D.e.symm y).property i
  have gt := sub_pos.mp (pos_of_mul_pos_right hi m)
  exact ⟨i,⟨fun h => gt.ne' (flat i h),y,pos_of_mul_pos_left hi (sub_nonneg.mpr gt.le),hy⟩,gt⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## VertexInj -/
section

/-!
# Projection on a closed vertex star

Contract two points to the vertex. Equal projections give equal projected
paths, so local injectivity along the paths gives equality in the star.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal unitInterval
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

def closedStar (v : D.V) : Set H.B.X :=
  {x | ∃ y ∈ D.star v, ∀ i, x ∈ D.star i → y ∈ D.star i}

def starTip (v : D.V) : H.B.X :=
  D.e (D.tip v)

theorem tip_face (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    StarGraph.SameFace (D.tip v) (D.e.symm x) := by
  obtain ⟨y,hy,sub⟩ := h
  refine ⟨D.e.symm y,fun i hi => ⟨?_,?_⟩⟩
  · exact ite_eq_right (fun eq : i = v => (D.in_star_iff y v).mp hy (eq ▸ hi))
  exact by_contra fun n => (D.in_star_iff y i).mp (sub i ((D.in_star_iff x i).mpr n)) hi

def starRay (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) : H.B.X :=
  D.e (StarGraph.line (D.tip v) (D.e.symm x) (D.tip_face v x h) t)

theorem starRay_coord (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) (i : D.V) :
    (D.e.symm (D.starRay v x h t)).val i =
      (1 - t.val) * (if i = v then 1 else 0) + t.val * (D.e.symm x).val i := by
  rw [starRay,D.e.symm_apply_apply]
  rfl

@[simp] theorem starRay_zero (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    D.starRay v x h 0 = D.starTip v := by
  rw [starRay,StarGraph.line_zero,starTip]

@[simp] theorem starRay_one (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    D.starRay v x h 1 = x := by
  rw [starRay,StarGraph.line_one,D.e.apply_symm_apply]

theorem continuous_starRay (v : D.V) {Y : Type*} [TopologicalSpace Y]
    {x : Y → H.B.X} {t : Y → I} (cx : Continuous x) (ct : Continuous t)
    (h : ∀ y, x y ∈ D.closedStar v) :
    Continuous (fun y => D.starRay v (x y) (h y) (t y)) := by
  exact D.e.continuous.comp (StarGraph.continuous_line
    (continuous_const (y := D.tip v)) (D.e.symm.continuous.comp cx) ct
    (fun y => D.tip_face v _ (h y)))

theorem starRay_continuous (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    Continuous (D.starRay v x h) :=
  D.continuous_starRay v (continuous_const (y := x)) continuous_id (fun _ => h)

theorem starRay_projection
    (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) :
    P.e (H.r.q (D.starRay v x h t)) =
      (1 - t.val) • P.e (H.r.q (D.starTip v)) + t.val • P.e (H.r.q x) := by
  obtain ⟨w,aff⟩ := D.project_cells
  change ∀ p, P.e (H.r.q (D.e p)) = Position.affine w p at aff
  rw [starRay,aff,Position.affine_line,← aff,← aff,D.e.apply_symm_apply,starTip]

theorem closedStar_inj (v : D.V) :
    InjOn (P.e ∘ H.r.q) (D.closedStar v) := by
  intro x hx y hy eq
  have loc : IsLocallyInjective (P.e ∘ H.r.q) :=
    (H.L.locally_injective H.last.full H.last.tracks H.r).comp_left P.emb.injective
  change P.e (H.r.q x) = P.e (H.r.q y) at eq
  have endpoint := Position.local_unique loc (D.starRay_continuous v x hx)
    (D.starRay_continuous v y hy)
    (by
      intro t
      change P.e (H.r.q (D.starRay v x hx t)) = P.e (H.r.q (D.starRay v y hy t))
      rw [D.starRay_projection,D.starRay_projection,eq]) (by simp)
  simpa only [starRay_one] using endpoint

variable (v : D.V)

def opposite : Set H.B.X := D.closedStar v \ D.star v

theorem opposite_zero (u : ↥(D.opposite v)) : (D.e.symm u.val).val v = 0 := by
  by_contra n
  exact u.property.2 ((D.in_star_iff u.val v).mpr n)

theorem starRay_height (u : ↥(D.opposite v)) (t : I) :
    (D.e.symm (D.starRay v u.val u.property.1 t)).val v = 1 - t.val := by
  simp [starRay_coord,D.opposite_zero v u]

theorem starRay_in_star (u : ↥(D.opposite v)) (t : I) :
    D.starRay v u.val u.property.1 t ∈ D.star v ↔ t.val < 1 := by
  change 0 < (D.e.symm _).val v ↔ _
  rw [D.starRay_height,sub_pos]

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## NoLines -/
section

/-!
# Avoiding finitely many affine lines in three dimensions

For each endpoint and each forbidden line choose a plane containing
both. A point off all these planes joins to the endpoints by straight
segments missing the lines. The argument also covers constant lines.
-/
@[expose] public section
namespace WeakSakuma
open Set Metric
noncomputable section
variable {I : Type} [Fintype I] (a b : I → R3)

omit [Fintype I] in
private theorem lines_planes (x : R3) :
    ∃ p : I → PlaneTest, ∀ i, (p i).eval x = 0 ∧ ∀ t : ℝ, (p i).eval (a i + t • b i) = 0 := by
  choose p h using fun i => PlaneTest.contains (a i) (b i) (x - a i)
  exact ⟨p,fun i => ⟨by simpa using h i 0 1,fun t => by simpa using h i t 0⟩⟩

theorem lines_dense : Dense {z | ¬ ∃ i : I, ∃ t : ℝ, z = a i + t • b i} := by
  obtain ⟨p,h⟩ := lines_planes a b 0
  apply (PlaneTest.avoid (finite_range p)).mono
  intro z hz
  rintro ⟨i,t,rfl⟩
  exact hz _ (mem_range_self i) ((h i).2 t)

omit [Fintype I] in
private theorem line_segment {y z : R3}
    (hy : ¬ ∃ i : I, ∃ t : ℝ, y = a i + t • b i) (p : I → PlaneTest)
    (h : ∀ i, (p i).eval y = 0 ∧ ∀ t : ℝ, (p i).eval (a i + t • b i) = 0)
    (hz : ∀ i, (p i).eval z ≠ 0) :
    segment ℝ y z ⊆ {w | ¬ ∃ i : I, ∃ t : ℝ, w = a i + t • b i} := by
  rintro _ ⟨u,v,_,_,sum,rfl⟩ ⟨i,t,eq⟩
  have zero := (h i).2 t
  rw [← eq,(p i).eval_mix _ _ sum,(h i).1,mul_zero,zero_add] at zero
  have ev := (mul_eq_zero.mp zero).resolve_right (hz i)
  have eu : u = 1 := by simpa [ev] using sum
  exact hy ⟨i,t,by simpa [eu,ev] using eq⟩

theorem no_lines (x : R3) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball x r \ {z | ∃ i : I, ∃ t : ℝ, z = a i + t • b i}) := by
  apply isPreconnected_of_forall_pair
  intro y hy w hw
  obtain ⟨p,hp⟩ := lines_planes a b y
  obtain ⟨q,hq⟩ := lines_planes a b w
  obtain ⟨z,hz,free⟩ :=
    (PlaneTest.avoid ((finite_range p).union (finite_range q))).inter_open_nonempty
      (ball x r) isOpen_ball (nonempty_ball.mpr hr)
  refine ⟨segment ℝ y z ∪ segment ℝ w z,union_subset ?_ ?_,
    Or.inl (left_mem_segment _ _ _),Or.inr (left_mem_segment _ _ _),
    (convex_segment y z).isPreconnected.union z (right_mem_segment _ _ _)
      (right_mem_segment _ _ _) (convex_segment w z).isPreconnected⟩
  · intro t ht
    exact ⟨(convex_ball x r).segment_subset hy.1 hz ht,
      line_segment a b hy.2 p hp (fun i => free _ (Or.inl (mem_range_self i))) ht⟩
  intro t ht
  exact ⟨(convex_ball x r).segment_subset hw.1 hz ht,
    line_segment a b hw.2 q hq (fun i => free _ (Or.inr (mem_range_self i))) ht⟩

end
end WeakSakuma
end
end

/-! ## InteriorLines -/
section

/-!
# Avoiding projected lines in the interior of the terminal space

The interior is dense and preconnected. In the interior the projection
is a local chart, and avoiding finitely many lines preserves these two
properties. The argument uses open balls and open half-balls in charts.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Filter Radial Metric
noncomputable section

private theorem open_dense_patches {X : Type} [TopologicalSpace X] {A G : Set X}
    (op : IsOpen A) (conn : IsPreconnected A) (dense : Dense G)
    (patch : ∀ x ∈ A, ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ (A ∩ G))) :
    IsPreconnected (A ∩ G) := by
  intro U V u v cover meetU meetV
  have closedCover : A ⊆ closure (A ∩ G ∩ U) ∪ closure (A ∩ G ∩ V) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left cover]
    intro x hx
    apply mem_closure_iff_nhds.mpr
    intro W hw
    obtain ⟨y,hg,hy,ha⟩ := dense.inter_nhds_nonempty (inter_mem hw (op.mem_nhds hx))
    exact ⟨y,hy,ha,hg⟩
  have hit (T : Set X) (h : (A ∩ G ∩ T).Nonempty) :
      (A ∩ closure (A ∩ G ∩ T)).Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx.1.1,subset_closure hx⟩
  obtain ⟨x,hx,hU,hV⟩ := isPreconnected_closed_iff.mp conn _ _ isClosed_closure
    isClosed_closure closedCover (hit _ meetU) (hit _ meetV)
  obtain ⟨W,hw,c⟩ := patch x hx
  have near (T : Set X) (h : x ∈ closure (A ∩ G ∩ T)) :
      (W ∩ (A ∩ G) ∩ T).Nonempty := by
    obtain ⟨y,hy,hg,ht⟩ := mem_closure_iff_nhds.mp h W hw
    exact ⟨y,⟨hy,hg⟩,ht⟩
  obtain ⟨y,⟨_,hg⟩,h⟩ := c U V u v (inter_subset_right.trans cover) (near _ hU) (near _ hV)
  exact ⟨y,hg,h⟩

theorem vertex_slice {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    {x : X} {G : Set X} (e : OpenPartialHomeomorph X Y) (src : x ∈ e.source) (T : Set Y)
    (reg : ∀ᶠ y in 𝓝 x, y ∈ G ↔ e y ∈ T)
    (conn : ∀ r : ℝ, 0 < r → IsPreconnected (ball (e x) r ∩ T)) :
    ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ G) := by
  obtain ⟨r,hr,sub,near,reg'⟩ := chart_ball e src (show {y | y ∈ G ↔ e y ∈ T} ∈ 𝓝 x from reg)
  refine ⟨_,near,?_⟩
  have eq : ball (e x) r ∩ e.symm ⁻¹' G = ball (e x) r ∩ T := by
    ext y
    apply and_congr_right
    intro hy
    have h : e.symm y ∈ G ↔ e (e.symm y) ∈ T := reg' (mem_image_of_mem _ hy)
    rwa [e.right_inv (sub hy)] at h
  rw [← image_inter_preimage,eq]
  exact (conn r hr).image e.symm (e.continuousOn_symm.mono (inter_subset_left.trans sub))

namespace Presentation.Rise
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
    (H : P.Rise f)

theorem interior_dense (charts : HasBoundaryCharts H.interiorSetᶜ) : Dense H.interiorSet :=
  fun _ => mem_closure_iff_nhds.mpr fun _ h => H.interior_near charts h

theorem interior_lines_dense {I : Type} [Fintype I] (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (a b : I → R3) : Dense {x : H.B.X | x ∈ H.interiorSet ∧
      ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i} := by
  apply dense_iff_inter_open.mpr
  intro U op ne
  obtain ⟨x,hx,xi⟩ := (H.interior_dense charts).inter_open_nonempty U op ne
  have near := H.projection_open cf xi
    (inter_mem (op.mem_nhds hx) ((H.interior_open cf).mem_nhds xi))
  obtain ⟨_,⟨y,⟨u,h⟩,rfl⟩,free⟩ := mem_closure_iff_nhds.mp (lines_dense a b _) _ near
  exact ⟨y,u,h,free⟩

theorem interior_slice (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    {A : Set H.B.X} {x : H.B.X} (ha : A ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ (A ∩ H.interiorSet)) := by
  by_cases hx : x ∈ H.interiorSet
  · obtain ⟨e,src,_⟩ := P.local_projection cf H.r.q x hx
    apply vertex_slice e src univ
    · filter_upwards [ha,(H.interior_open cf).mem_nhds hx] with y ay hy
      exact iff_of_true ⟨ay,hy⟩ (mem_univ _)
    intro r _
    rw [inter_univ]
    exact (convex_ball _ _).isPreconnected
  obtain ⟨e,src,base⟩ := charts x hx
  apply vertex_slice e src {y | 0 < y.val.2} _ (fun r _ => Frontier.Sector.cap_preconnected _ r)
  filter_upwards [ha,e.open_source.mem_nhds src] with y ay hy
  have h : y ∉ H.interiorSet ↔ (e y).val.2 = 0 := base y hy
  exact ⟨fun a => lt_of_le_of_ne (e y).property (fun p => h.mpr p.symm a.2),
    fun p => ⟨ay,Classical.byContradiction (fun a => (show 0 < (e y).val.2 from p).ne' (h.mp a))⟩⟩

private theorem patch_interior (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    {A : Set H.B.X} (op : IsOpen A) (conn : IsPreconnected A) :
    IsPreconnected (A ∩ H.interiorSet) := by
  apply open_dense_patches op conn (H.interior_dense charts)
  intro x ha
  exact H.interior_slice cf charts (op.mem_nhds ha)

theorem patch_lines {I : Type} [Fintype I] (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) {A : Set H.B.X}
    (op : IsOpen A) (conn : IsPreconnected A) (a b : I → R3) :
    IsPreconnected (A ∩ {x : H.B.X | x ∈ H.interiorSet ∧
      ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i}) := by
  let G := {x : H.B.X | x ∈ H.interiorSet ∧
    ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i}
  have eq : A ∩ G = (A ∩ H.interiorSet) ∩ G :=
    Set.ext fun x => ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [eq]
  have opened := op.inter (H.interior_open cf)
  apply open_dense_patches opened (H.patch_interior cf charts op conn)
    (H.interior_lines_dense cf charts a b)
  intro x hx
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx.2
  apply vertex_slice e src {z | ¬ ∃ i : I, ∃ t : ℝ, z = a i + t • b i} _
    (fun r hr => no_lines a b _ hr)
  filter_upwards [opened.mem_nhds hx] with y hy
  have h : P.e (H.r.q y) = e y := congrFun eq y
  change y ∈ A ∩ H.interiorSet ∧ y ∈ H.interiorSet ∧ (¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q y) = a i + t • b i) ↔ (¬ ∃ i : I, ∃ t : ℝ, e y = a i + t • b i)
  rw [h,and_iff_right hy,and_iff_right hy.2]

end Presentation.Rise
end
end WeakSakuma
end
end

/-! ## PureTop -/
section

/-!
# Every simplex of the terminal level extends to a tetrahedron

Choose a nearby interior point off all the projected edges. Its support
already contains three vertices. If there are exactly three, an open
projection reaches one side of their plane and provides a fourth.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Filter Radial Tower
noncomputable section

theorem line_through_pair {V E : Type} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (v : V → E) (u : V → ℝ)
    (total : ∑ i, u i = 1) {a b : V} (sub : {i | u i ≠ 0} ⊆ {a,b}) :
    ∑ i, u i • v i = v a + u b • (v b - v a) := by
  have diff : (∑ i, u i • v i) - v a = ∑ i, u i • (v i - v a) := by
    simp [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,total]
  rw [add_comm,← sub_eq_iff_eq_add,diff]
  apply Finset.sum_eq_single b
  · intro i _ ne
    by_cases e : u i = 0
    · simp [e]
    have eq : i = a := (show i = a ∨ i = b from sub e).resolve_right ne
    simp [eq]
  simp

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
  {H : P.Rise f} (D : H.Triangulation)

theorem support_eq (x : H.B.X) : {i | x ∈ D.star i} = {i | (D.e.symm x).val i ≠ 0} :=
  Set.ext (D.in_star_iff x)

/-- Moving from the boundary to the interior requires a new vertex. -/
theorem grows {x y : H.B.X} (hx : x ∈ H.interiorSetᶜ) (hy : y ∈ H.interiorSet) :
    ∃ i, x ∉ D.star i ∧ y ∈ D.star i := by
  obtain ⟨B,bd⟩ := D.boundary
  obtain ⟨i,hi,off⟩ := not_subset.mp (mt (D.mark_bd bd y).mpr (not_not.mpr hy))
  exact ⟨i,fun m => off ((D.mark_bd bd x).mp hx m),hi⟩

theorem boundary_size (charts : HasBoundaryCharts H.interiorSetᶜ)
    {x : H.B.X} (hx : x ∈ H.interiorSetᶜ) : {i | x ∈ D.star i}.ncard ≤ 3 := by
  obtain ⟨y,keep,hy⟩ := H.interior_near charts (D.stars_near x)
  obtain ⟨i,miss,hit⟩ := D.grows hx hy
  have lt : {i | x ∈ D.star i} ⊂ {i | y ∈ D.star i} :=
    ⟨fun ⦃k⦄ => keep k,fun sub => miss (sub hit)⟩
  have full := D.dim (D.e.symm y)
  rw [← D.support_eq y] at full
  exact Nat.le_of_lt_succ ((ncard_lt_ncard lt).trans_le full)

theorem edge_pair (x : H.B.X) (le : {i | x ∈ D.star i}.ncard ≤ 2) :
    ∃ a b, {i | x ∈ D.star i} ⊆ {a,b} := by
  have pos : 0 < {i | x ∈ D.star i}.ncard :=
    (ncard_pos (toFinite _)).mpr (D.K.star_exists D.e x)
  rcases show {i | x ∈ D.star i}.ncard = 1 ∨ {i | x ∈ D.star i}.ncard = 2 from by omega with h|h
  · obtain ⟨a,e⟩ := ncard_eq_one.mp h
    exact ⟨a,a,by simp [e]⟩
  obtain ⟨a,b,_,e⟩ := ncard_eq_two.mp h
  exact ⟨a,b,e.subset⟩

theorem off_edges {v : D.V → R3}
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    {x : H.B.X} (off : ¬ ∃ p : D.V × D.V, ∃ t : ℝ,
      P.e (H.r.q x) = v p.1 + t • (v p.2 - v p.1)) : 3 ≤ {i | x ∈ D.star i}.ncard := by
  by_contra! lt
  obtain ⟨i,j,sub⟩ := D.edge_pair x (Nat.le_of_lt_succ lt)
  rw [D.support_eq] at sub
  have eq := aff (D.e.symm x)
  rw [D.e.apply_symm_apply] at eq
  exact off ⟨(i,j),_,eq.trans (line_through_pair v _ (D.K.total _ (D.e.symm x).property) sub)⟩

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
end

/-! ## BoundaryPure -/
section

/-!
# Boundary purity at the top level

A maximal boundary face on at most two vertices would give a planar
injection with image in a line. Openness in the plane rules this out.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Metric Filter
noncomputable section

theorem no_plane_line {p : Plane} {U : Set Plane} (hu : U ∈ 𝓝 p)
    (f : Plane → ℝ) (c : ContinuousOn f U) (inj : InjOn f U) : False := by
  have a := plane_interior (f := fun x => (f x,(0 : ℝ))) hu (c.prodMk continuousOn_const)
    (fun _ hx _ hy e => inj hx hy (congrArg Prod.fst e))
  have b := isOpenMap_snd.image_mem_nhds a
  obtain ⟨t,ht,y,⟨z,_,rfl⟩,rfl⟩ := (dense_compl_singleton (0 : ℝ)).inter_nhds_nonempty b
  exact ht rfl

private theorem boundary_no_line {X : Type} [TopologicalSpace X] {E : Set X} {y : X}
    (hy : y ∈ E) (chart : BoundaryChartAt E y) {U : Set X} (near : U ∈ 𝓝 y)
    (f : X → ℝ) (cf : Continuous f) (inj : InjOn f (E ∩ U)) : False := by
  obtain ⟨e,src,bd⟩ := chart
  have tgt := e.map_source src
  let j := fun p : Plane => (⟨(p,0),show (0:ℝ) ≤ 0 from le_rfl⟩ : HalfSpace3)
  have cj : Continuous j := (continuous_id.prodMk continuous_const).subtype_mk _
  have eq : j (e y).val.1 = e y := Subtype.ext (Prod.ext rfl ((bd y src).mp hy).symm)
  let A := j ⁻¹' (e.target ∩ e.symm ⁻¹' U)
  have a : A ∈ 𝓝 (e y).val.1 := by
    apply cj.continuousAt
    rw [eq]
    exact inter_mem (e.open_target.mem_nhds tgt)
      (e.continuousAt_symm tgt (by rwa [e.left_inv src]))
  have c : ContinuousOn (e.symm ∘ j) A :=
    e.continuousOn_symm.comp cj.continuousOn (fun _ h => h.1)
  have mem (p : Plane) (hp : p ∈ A) : e.symm (j p) ∈ E ∩ U := by
    refine ⟨(bd _ (e.map_target hp.1)).mpr ?_,hp.2⟩
    rw [e.right_inv hp.1]
  apply no_plane_line a (f ∘ e.symm ∘ j) (cf.comp_continuousOn c)
  intro p hp q hq h
  have k := inj (mem p hp) (mem q hq) h
  exact congrArg (fun z : HalfSpace3 => z.val.1) (e.symm.injOn hp.1 hq.1 k)

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation)

theorem boundary_pure (charts : HasBoundaryCharts H.interiorSetᶜ) (x : H.B.X)
    (hx : x ∈ H.interiorSetᶜ) :
    ∃ y ∈ H.interiorSetᶜ, (∀ i, x ∈ D.star i → y ∈ D.star i) ∧
      {i | y ∈ D.star i}.ncard = 3 := by
  classical
  let supp := fun y : H.B.X => {i | y ∈ D.star i}
  let S := {y ∈ H.interiorSetᶜ | supp x ⊆ supp y}
  obtain ⟨y,⟨hy,inc⟩,maximal⟩ := Set.Finite.exists_maximalFor' supp S (toFinite _)
    ⟨x,hx,Subset.rfl⟩
  refine ⟨y,hy,fun _ m => inc m,?_⟩
  have le : (supp y).ncard ≤ 3 := D.boundary_size charts hy
  change (supp y).ncard = 3
  by_contra ne
  have small : (supp y).ncard ≤ 2 := by omega
  obtain ⟨a,b,pair⟩ := D.edge_pair y small
  have off (z) (hz : z ∈ H.interiorSetᶜ ∩ {z | ∀ k, y ∈ D.star k → z ∈ D.star k})
      (k) (ka : k ≠ a) (kb : k ≠ b) : (D.e.symm z).val k = 0 := by
    have yz : supp y ⊆ supp z := fun k h => hz.2 k h
    have sub : supp z ⊆ ({a,b} : Set D.V) := (maximal ⟨hz.1,inc.trans yz⟩ yz).trans pair
    rw [show supp z = _ from D.support_eq z] at sub
    exact by_contra fun nz => (sub nz).elim ka kb
  apply boundary_no_line hy (charts _ hy) (D.stars_near y)
    (fun z => (D.e.symm z).val b) ((continuous_apply b).comp D.e.symm.continuous.subtype_val)
  intro z hz w hw e
  apply D.e.symm.injective
  apply Tower.Complex.from_all_but_one _ _ a
  intro k ka
  by_cases kb : k = b
  · subst k
    exact e
  rw [off z hz k ka kb,off w hw k ka kb]

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
end

/-! ## LinkCount -/
section

/-!
# Flags of simplices and links

Deleting a distinguished vertex gives a bijection from simplices
through that vertex to the simplices of its link. This bijection
preserves face inclusions and counts each simplex once per vertex.
Use the actual neighbors as labels from the outset. Only positive
dimensional flags, with a nonempty face after deletion, are counted.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

variable {V X : Type} (U : V → Set X)

abbrev LinkVertex (v : V) := {i : V // i ≠ v ∧ (U v ∩ U i).Nonempty}

abbrev linkFamily (v : V) (i : LinkVertex U v) := U v ∩ U i.val

namespace Overlap
open scoped Classical
variable (v : V) {k l : ℕ}

/-- Delete the marked vertex from an incident simplex. -/
def dropVertex (s : {s : Overlap U (k+1) // v ∈ s.val}) :
    Overlap (linkFamily U v) k := by
  let P (i : V) := i ≠ v ∧ (U v ∩ U i).Nonempty
  refine ⟨s.val.val.subtype P, ?_⟩
  obtain ⟨x,hx⟩ := s.val.property.2
  refine ⟨?_,x,fun i hi => ⟨hx _ s.property,hx i.val (Finset.mem_subtype.mp hi)⟩⟩
  have eq : s.val.val.filter P = s.val.val.erase v := by
    ext i
    rw [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,x,hx _ s.property,hx _ h.2⟩⟩
  rw [Finset.card_subtype,eq,Finset.card_erase_of_mem s.property,s.val.property.1,Nat.add_sub_cancel]

theorem drop_sub {s : {s : Overlap U (k+1) // v ∈ s.val}}
    {t : {t : Overlap U (l+1) // v ∈ t.val}} :
    (dropVertex U v s).val ⊆ (dropVertex U v t).val ↔ s.val.val ⊆ t.val.val := by
  constructor
  · intro h i hi
    by_cases e : i = v
    · exact e.symm ▸ t.property
    obtain ⟨x,hx⟩ := s.val.property.2
    have m : (⟨i,e,x,hx _ s.property,hx i hi⟩ : LinkVertex U v) ∈ (dropVertex U v s).val := Finset.mem_subtype.mpr hi
    exact Finset.mem_subtype.mp (h m)
  intro h _ hi
  exact Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hi))

theorem drop_inj : Injective (dropVertex U v (k := k)) := by
  intro s t h
  refine Subtype.ext (Subtype.ext (Finset.Subset.antisymm
    ((drop_sub U v).mp ?_) ((drop_sub U v).mp ?_)))
  · rw [h]
  rw [h]

theorem drop_surj (h : 0 < k) : Surjective (dropVertex U v (k := k)) := by
  intro y
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (y.property.1.symm ▸ h)
  obtain ⟨x,hx⟩ := y.property.2
  let f := Embedding.subtype (fun i : V => i ≠ v ∧ (U v ∩ U i).Nonempty)
  let s := insert v (y.val.map f)
  have n : v ∉ y.val.map f := by
    intro e
    obtain ⟨i,_,p⟩ := Finset.mem_map.mp e
    exact i.property.1 p
  have card : s.card = k+1 := by
    rw [show s = _ from rfl,Finset.card_insert_of_notMem n,Finset.card_map,y.property.1]
  have all (w) (hw : w ∈ s) : x ∈ U w := by
    rcases Finset.mem_insert.mp hw with rfl|q
    · exact (hx i hi).1
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp q
    exact (hx i hi).2
  let t : Overlap U (k+1) := ⟨s,card,x,all⟩
  refine ⟨⟨t,Finset.mem_insert_self _ _⟩,Subtype.ext ?_⟩
  ext i
  change i ∈ s.subtype (fun i => i ≠ v ∧ (U v ∩ U i).Nonempty) ↔ i ∈ y.val
  rw [Finset.mem_subtype,Finset.mem_insert,or_iff_right i.property.1]
  exact Finset.mem_map' f

end Overlap

theorem sum_links [Fintype V] (k : ℕ) (pos : 0 < k) :
    (∑ v : V, (Nat.card (Overlap (linkFamily U v) k) : ℤ)) =
      (k+1 : ℤ) * Nat.card (Overlap U (k+1)) := by
  classical
  have count (v : V) : (Nat.card (Overlap (linkFamily U v) k) : ℤ) =
      ∑ s : Overlap U (k+1), if v ∈ s.val then (1:ℤ) else 0 := by
    let eq := Equiv.ofBijective (Overlap.dropVertex U v)
      ⟨Overlap.drop_inj U v,Overlap.drop_surj U v pos⟩
    rw [← Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  simp_rw [count]
  rw [Finset.sum_comm]
  have flags (s : Overlap U (k+1)) :
      (∑ v : V, if v ∈ s.val then (1:ℤ) else 0) = (k+1 : ℤ) := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,s.property.1]
    simp
  simp_rw [flags]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,mul_comm]


end
end WeakSakuma.Terminal
end
end

/-! ## TriangleFaces -/
section

/-!
# Realizations and cofaces in the terminal triangulation

The barycenter realizes any nonempty overlap with its exact support.
For a triangular support the extra stars are in bijection with the
tetrahedra containing that triangle.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Tower Radial Terminal
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem overlap_point {k : ℕ} (t : Overlap D.star k) (pos : 0 < k) :
    ∃ x : H.B.X, {i | x ∈ D.star i} = (↑t.val : Set D.V) := by
  classical
  obtain ⟨x,hx⟩ := t.property.2
  have n : (0:ℝ) < t.val.card := by rw [t.property.1]; exact_mod_cast pos
  let u (v : D.V) := if v ∈ t.val then (1 / t.val.card : ℝ) else 0
  have mem : u ∈ D.K.points := by
    apply D.K.face _ (D.e.symm x).property
    · intro v
      unfold u
      split <;> positivity
    · simp only [u,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
      exact mul_one_div_cancel n.ne'
    intro v h
    exact if_neg fun hv => ((D.in_star_iff x v).mp (hx v hv)) h
  refine ⟨D.e ⟨u,mem⟩,?_⟩
  ext i
  rw [mem_setOf,D.in_star_iff,D.e.symm_apply_apply,Finset.mem_coe]
  change u i ≠ 0 ↔ _
  by_cases hi : i ∈ t.val
  · rw [show u i = _ from if_pos hi]
    exact iff_of_true (one_div_pos.mpr n).ne' hi
  rw [show u i = 0 from if_neg hi]
  simp [hi]

theorem simplex {k : ℕ} {S : Set D.V} (x : H.B.X)
    (sub : S ⊆ {i | x ∈ D.star i}) (card : S.ncard = k) :
    ∃ s : Overlap D.star k, (↑s.val : Set D.V) = S := by
  rw [Set.ncard_eq_toFinset_card] at card
  exact ⟨⟨(toFinite S).toFinset,card,x,fun _ h => sub ((toFinite S).mem_toFinset.mp h)⟩,
    Finite.coe_toFinset _⟩

theorem extra_count {x : H.B.X} {t : Overlap D.star 3}
    (eq : {i | x ∈ D.star i} = (↑t.val : Set D.V)) :
    (D.extra x).ncard = ({s : Overlap D.star 4 | t.val ⊆ s.val} : Set _).ncard := by
  classical
  have supp (i : D.V) : x ∈ D.star i ↔ i ∈ t.val := Set.ext_iff.mp eq i
  have off {i} (h : i ∈ D.extra x) : i ∉ t.val := fun a => h.1 ((supp i).mpr a)
  let extend (i : D.V) (hi : i ∈ D.extra x) : Overlap D.star 4 := by
    refine ⟨insert i t.val,?_,?_⟩
    · rw [Finset.card_insert_of_notMem (off hi),t.property.1]
    obtain ⟨y,hy,sub⟩ := hi.2
    refine ⟨y,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact hy
    exact sub j ((supp j).mpr m)
  refine Set.ncard_congr extend (fun i _ => Finset.subset_insert _ _) ?_ ?_
  · intro i j hi hj same
    have m : i ∈ (extend i hi).val := Finset.mem_insert_self _ _
    rw [same] at m
    exact (Finset.mem_insert.mp m).resolve_right (off hi)
  intro s hs
  change t.val ⊆ s.val at hs
  obtain ⟨i,hit,e⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hs,by rw [t.property.1,s.property.1]⟩
  obtain ⟨y,hy⟩ := s.property.2
  have m : i ∈ D.extra x := ⟨fun a => hit ((supp i).mp a),
    y,hy i (by rw [← e]; exact Finset.mem_insert_self _ _),
    fun j hj => hy j (hs ((supp j).mp hj))⟩
  exact ⟨i,m,Subtype.ext e⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## InducedFaces -/
section

/-!
# The induced nerve on a subset of labels

A simplex belongs to the induced nerve exactly when all its vertices
belong to the label subset. In particular every side of an included
triangle comes from an edge of the induced nerve.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {V X : Type} (U : V → Set X) (W : Set V)

abbrev induced (v : ↥W) := U v.val

/-- Include an overlap by forgetting that each label belongs to W. -/
def includeFace {k : ℕ} : Overlap (induced U W) k ↪ Overlap U k where
  toFun s := ⟨s.val.map (Embedding.subtype (· ∈ W)),by rw [Finset.card_map,s.property.1],by
    obtain ⟨x,h⟩ := s.property.2
    refine ⟨x,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact h j hj⟩
  inj' := by
    intro a b h
    exact Subtype.ext (Finset.map_injective (Embedding.subtype (· ∈ W)) (congrArg Subtype.val h))

theorem include_subset {k l : ℕ} (s : Overlap (induced U W) k) (t : Overlap (induced U W) l) :
    (includeFace U W s).val ⊆ (includeFace U W t).val ↔ s.val ⊆ t.val :=
  Finset.map_subset_map (f := Embedding.subtype (· ∈ W))

theorem include_range {k : ℕ} (t : Overlap U k) :
    t ∈ Set.range (includeFace U W) ↔ (↑t.val : Set V) ⊆ W := by
  classical
  constructor
  · rintro ⟨s,rfl⟩ i hi
    change i ∈ s.val.map (Embedding.subtype (· ∈ W)) at hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  intro h
  obtain ⟨x,hx⟩ := t.property.2
  let f := Embedding.subtype (· ∈ W)
  let u := t.val.subtype (· ∈ W)
  have eq : u.map f = t.val := Finset.subtype_map_of_mem (fun _ hi => h hi)
  have size : u.card = k := by rw [← Finset.card_map f,eq,t.property.1]
  exact ⟨⟨u,size,x,fun i hi => hx i.val (Finset.mem_subtype.mp hi)⟩,Subtype.ext eq⟩

/-- Every face of an included simplex is also an included simplex. -/
theorem include_of_subset {k l : ℕ} (s : Overlap U k) (t : Overlap (induced U W) l)
    (h : s.val ⊆ (includeFace U W t).val) :
    ∃ r : Overlap (induced U W) k, includeFace U W r = s ∧ r.val ⊆ t.val := by
  have sub := (include_range U W _).mp (mem_range_self t)
  obtain ⟨r,rfl⟩ := (include_range U W s).mpr (fun _ hi => sub (h hi))
  exact ⟨r,rfl,(include_subset U W r t).mp h⟩

/-- Edge incidence in an enumeration of the ambient two-skeleton. -/
theorem include_edge {S : Skeleton} (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (a : Fin S.e) (t : Overlap (induced U W) 3)
    (h : a ∈ S.sidesOf (T.symm (includeFace U W t))) :
    ∃ r : Overlap (induced U W) 2, includeFace U W r = E a ∧ r.val ⊆ t.val := by
  apply include_of_subset U W
  simpa only [T.apply_symm_apply] using (sides a _).mp h

end
end WeakSakuma.Terminal
end
end

/-! ## BoundaryCofaces -/
section

/-!
# Every simplex of the boundary lies in a boundary triangle

Realize a simplex at its barycenter. Boundary purity extends that
support to a three-element support, which lies in the induced nerve.
The resulting incidence statement is independent of the numbering.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Terminal
noncomputable section

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem boundary_extend (charts : HasBoundaryCharts H.interiorSetᶜ) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (x : H.B.X) {A : Set D.V} (ne : A.Nonempty)
    (hit : A ⊆ {i | x ∈ D.star i}) (sub : A ⊆ W) :
    ∃ s : Overlap D.star 3, A ⊆ (↑s.val : Set D.V) ∧ (↑s.val : Set D.V) ⊆ W := by
  obtain ⟨t,eq⟩ := D.simplex x hit rfl
  obtain ⟨z,hz⟩ := D.overlap_point t (Set.ncard_pos (toFinite A) |>.mpr ne)
  have h := hz.trans eq
  obtain ⟨y,hy,keep,size⟩ := D.boundary_pure charts z
    ((D.mark_bd bd z).mpr (h ▸ sub))
  obtain ⟨s,sy⟩ := D.simplex y Subset.rfl size
  exact ⟨s,fun i hi => sy.symm.subset (keep i (h.symm.subset hi)),
    sy.subset.trans ((D.mark_bd bd y).mp hy)⟩

theorem boundary_cofaces (charts : HasBoundaryCharts H.interiorSetᶜ) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    {k : ℕ} (pos : 0 < k) (t : Overlap (induced D.star W) k) :
    ∃ s : Overlap (induced D.star W) 3, t.val ⊆ s.val := by
  let r := includeFace D.star W t
  obtain ⟨x,hx⟩ := r.property.2
  have ne : (↑r.val : Set D.V).Nonempty := Finset.coe_nonempty.mpr
    (Finset.card_pos.mp (r.property.1.symm ▸ pos))
  obtain ⟨b,inc,part⟩ := D.boundary_extend charts bd x ne (fun i h => hx i h)
    ((include_range D.star W _).mp (mem_range_self t))
  obtain ⟨s,hs⟩ := (include_range D.star W b).mpr part
  exact ⟨s,(include_subset D.star W t s).mp (by rwa [hs])⟩

end Presentation.Rise.Triangulation

theorem Terminal.overlap_full_cover {V X : Type} (U : V → Set X) (S : Skeleton)
    (v : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (ends : ∀ a i, i ∈ (E a).val ↔ i = v (S.left a) ∨ i = v (S.right a))
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (ne : ∀ i, (U i).Nonempty)
    (pure : ∀ {k : ℕ}, 0 < k → ∀ t : Overlap U k, ∃ s : Overlap U 3, t.val ⊆ s.val) :
    (∀ w, ∃ a, w = S.left a ∨ w = S.right a) ∧ (∀ a, ∃ t, a ∈ S.sidesOf t) := by
  classical
  constructor
  · intro w
    obtain ⟨x,hx⟩ := ne (v w)
    let p : Overlap U 1 := ⟨{v w},Finset.card_singleton _,x,
      fun i hi => (Finset.mem_singleton.mp hi).symm ▸ hx⟩
    obtain ⟨s,sub⟩ := pure (by decide) p
    obtain ⟨e,inc,into,card⟩ := Finset.exists_subsuperset_card_eq sub
      (show p.val.card ≤ 2 by rw [p.property.1]; decide) (by rw [s.property.1]; decide)
    obtain ⟨y,hy⟩ := s.property.2
    let edge : Overlap U 2 := ⟨e,card,y,fun j hj => hy j (into hj)⟩
    obtain ⟨a,ha⟩ := E.surjective edge
    have here : v w ∈ (E a).val := by rw [ha]; exact inc (Finset.mem_singleton_self _)
    exact ⟨a,((ends a (v w)).mp here).imp (fun h => v.injective h) (fun h => v.injective h)⟩
  intro a
  obtain ⟨s,sub⟩ := pure (by decide) (E a)
  exact ⟨T.symm s,(sides _ _).mpr (by rwa [T.apply_symm_apply])⟩

end
end WeakSakuma
end
end

/-! ## TetraLocal -/
section

/-!
# The fourth vertex is constant on a connected side of a triangle

All three coordinates of the face stay positive near the given point.
Since no support has size greater than four, stars of the remaining
vertices are pairwise disjoint there. Each incident tetrahedron reaches
every neighborhood along its ray from the opposite vertex.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial unitInterval
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)
  {x : H.B.X} {i j : D.V}

theorem extra_near (hi : i ∈ D.extra x) {W : Set H.B.X} (near : W ∈ 𝓝 x) :
    (W ∩ D.star i).Nonempty := by
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,zero_lt_one⟩
  have hx : x ∈ D.closedStar i := hi.2
  have hit : ∀ᶠ t in 𝓝[<] (1 : I), D.starRay i x hx t ∈ W :=
    (D.starRay_continuous i x hx).continuousWithinAt
    (x := 1) (s := Iio 1) (show W ∈ 𝓝 (D.starRay i x hx 1) by rwa [D.starRay_one])
  obtain ⟨t,h,ht⟩ := (hit.and self_mem_nhdsWithin).exists
  refine ⟨_,h,?_⟩
  exact (D.starRay_in_star i ⟨x,hx,hi.1⟩ t).mpr ht

theorem extra_inside (charts : HasBoundaryCharts H.interiorSetᶜ)
    (card : {i | x ∈ D.star i}.ncard = 3)
    {y : H.B.X} (sub : ∀ j, x ∈ D.star j → y ∈ D.star j)
    (miss : x ∉ D.star i) (yi : y ∈ D.star i) : y ∈ H.interiorSet := by
  by_contra h
  have lt : {k | x ∈ D.star k} ⊂ {k | y ∈ D.star k} :=
    ⟨fun ⦃k⦄ => sub k,fun back => miss (back yi)⟩
  exact (ncard_lt_ncard lt).not_ge ((D.boundary_size charts h).trans_eq card.symm)

theorem single_extra (card : {i | x ∈ D.star i}.ncard = 3)
    {G : Set H.B.X} (conn : IsPreconnected G)
    (base : ∀ y ∈ G, ∀ k, x ∈ D.star k → y ∈ D.star k)
    (more : ∀ y ∈ G, ∃ k, x ∉ D.star k ∧ y ∈ D.star k)
    (hi : x ∉ D.star i) (hj : x ∉ D.star j)
    (a : (G ∩ D.star i).Nonempty) (b : (G ∩ D.star j).Nonempty) : i = j := by
  let _ := isPreconnected_iff_preconnectedSpace.mp conn
  choose g hg using fun y : G => more y y.property
  have uniq (y : G) (k) (miss : x ∉ D.star k) (hit : y.val ∈ D.star k) : k = g y := by
    have h : k ∈ {j | y.val ∈ D.star j} := hit
    rw [D.fourth card (base _ y.property) (hg y).1 (hg y).2] at h
    exact h.resolve_right miss
  have lc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [(continuous_subtype_val.tendsto y).eventually
      ((D.K.star_open D.e (g y)).mem_nhds (hg y).2)] with z hz
    exact (uniq z _ (hg y).1 hz).symm
  obtain ⟨y,yG,yi⟩ := a
  obtain ⟨z,zG,zj⟩ := b
  exact (uniq ⟨y,yG⟩ i hi yi).trans ((lc.apply_eq_of_preconnectedSpace _ _).trans
    (uniq ⟨z,zG⟩ j hj zj).symm)

theorem boundary_unique (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (card : {i | x ∈ D.star i}.ncard = 3) (hx : x ∉ H.interiorSet)
    (hi : i ∈ D.extra x) (hj : j ∈ D.extra x) : i = j := by
  obtain ⟨U,near,conn⟩ := H.interior_slice cf charts (D.stars_near x)
  have hit (k) (hk : k ∈ D.extra x) :
      ((U ∩ ({y | ∀ j, x ∈ D.star j → y ∈ D.star j} ∩ H.interiorSet)) ∩ D.star k).Nonempty := by
    obtain ⟨y,⟨wy,sub⟩,yk⟩ := D.extra_near hk (inter_mem near (D.stars_near x))
    exact ⟨y,⟨wy,sub,D.extra_inside charts card sub hk.1 yk⟩,yk⟩
  exact D.single_extra card conn (fun _ h => h.2.1) (fun _ h => D.grows hx h.2.2)
    hi.1 hj.1 (hit i hi) (hit j hj)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## TetraSides -/
section

/-!
# A triangle has at most two incident tetrahedra

In a boundary chart, the interior of a small half-ball is connected.
At an interior point, each of the two open sides cut out by the
triangle is connected. On each such set the fourth vertex is unique.
-/

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial
open scoped Classical
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)
    {x : H.B.X} {L : R3 →ₗ[ℝ] ℝ} {i j : D.V} {a b : ℝ}

theorem positive_unique (cf : Continuous F)
    (card : {i | x ∈ D.star i}.ncard = 3) (hx : x ∈ H.interiorSet)
    {v : D.V → R3} (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    {c : ℝ} (flat : ∀ i, x ∈ D.star i → L (v i) = c)
    (hi : i ∈ D.extra x) (hj : j ∈ D.extra x)
    (si : c < L (v i)) (sj : c < L (v j)) : i = j := by
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx
  let A := {y | ∀ k, x ∈ D.star k → y ∈ D.star k}
  let G := {y | c < L (P.e (H.r.q y))}
  have reg : ∀ᶠ y in 𝓝 x, y ∈ A ∩ G ↔ e y ∈ {z | c < L z} := by
    filter_upwards [D.stars_near x] with y hy
    have E : P.e (H.r.q y) = e y := congrFun eq y
    exact (and_iff_right (show y ∈ A from hy)).trans
      (show c < L (P.e (H.r.q y)) ↔ c < L (e y) by rw [E])
  obtain ⟨U,near,conn⟩ := vertex_slice e src _ reg fun r _ =>
    ((convex_ball _ r).inter (convex_halfSpace_gt L.isLinear c)).isPreconnected
  have hit (k) (hk : k ∈ D.extra x) (sg : c < L (v k)) :
      ((U ∩ (A ∩ G)) ∩ D.star k).Nonempty := by
    obtain ⟨y,⟨wy,sub⟩,yk⟩ := D.extra_near hk (inter_mem near (D.stars_near x))
    refine ⟨y,⟨wy,sub,sub_pos.mp ?_⟩,yk⟩
    rw [D.projected_height aff L c y,Fintype.sum_eq_single k]
    · exact mul_pos (show 0 < (D.e.symm y).val k from yk) (sub_pos.mpr sg)
    intro t ne
    by_cases h : y ∈ D.star t
    · have ht : t ∈ {i | y ∈ D.star i} := h
      rw [D.fourth card sub hk.1 yk] at ht
      rw [flat t (ht.resolve_left ne),sub_self,mul_zero]
    rw [not_ne_iff.mp (mt (D.in_star_iff y t).mpr h),zero_mul]
  refine D.single_extra card conn (fun _ h => h.2.1) ?_ hi.1 hj.1 (hit i hi si) (hit j hj sj)
  intro y hy
  by_contra! small
  exact (show c < L (P.e (H.r.q y)) from hy.2.2).ne'
    (D.triangle_height aff fun t ht => flat t (by_contra fun h => small t h ht))

theorem triangle_sides (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (x : H.B.X)
    (card : {i | x ∈ D.star i}.ncard = 3) :
    (D.extra x).ncard = if x ∈ H.interiorSetᶜ then 1 else 2 := by
  split
  · next hx =>
      obtain ⟨y,keep,hy⟩ := H.interior_near charts (D.stars_near x)
      obtain ⟨i,miss,hit⟩ := D.grows hx hy
      have hi : i ∈ D.extra x := ⟨miss,y,hit,keep⟩
      exact ncard_eq_one.mpr ⟨i,Subset.antisymm
        (fun _ hj => D.boundary_unique cf charts card hx hj hi) (singleton_subset_iff.mpr hi)⟩
  rename_i hx
  have inside : x ∈ H.interiorSet := not_not.mp hx
  obtain ⟨v,aff⟩ := D.project_cells
  obtain ⟨L,c,nz,flat⟩ := triangle_normal v _ card
  have minus (t) (ht : x ∈ D.star t) : (-L) (v t) = -c := congrArg Neg.neg (flat t ht)
  obtain ⟨i,hi,pi⟩ := D.extra_direction cf inside aff nz flat
  obtain ⟨j,hj,nj⟩ := D.extra_direction cf inside aff (neg_ne_zero.mpr nz) minus
  have nj' : L (v j) < c := neg_lt_neg_iff.mp nj
  have ne : i ≠ j := fun eq => nj'.not_gt (eq ▸ pi)
  refine ncard_eq_two.mpr ⟨i,j,ne,Subset.antisymm ?_ (insert_subset_iff.mpr
    ⟨hi,singleton_subset_iff.mpr hj⟩)⟩
  intro k hk
  rcases lt_trichotomy c (L (v k)) with pos | eq | neg
  · exact Or.inl (D.positive_unique cf card inside aff flat hk hi pos pi)
  · exfalso
    obtain ⟨miss,y,yi,sub⟩ := hk
    have at_y : ∀ j, y ∈ D.star j → L (v j) = c := by
      intro t ht
      have h : t ∈ {k | y ∈ D.star k} := ht
      rw [D.fourth card sub miss yi] at h
      rcases h with rfl|h
      · exact eq.symm
      exact flat t h
    obtain ⟨t,⟨ny,z,zt,s'⟩,_⟩ := D.extra_direction cf (D.extra_inside charts card sub miss yi)
      aff nz at_y
    have mem : t ∈ {k | z ∈ D.star k} := zt
    rw [D.fourth card (fun k h => s' k (sub k h)) miss (s' _ yi),← D.fourth card sub miss yi] at mem
    exact ny mem
  exact Or.inr (D.positive_unique cf card inside aff minus hk hj (neg_lt_neg neg) nj)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## TetraConnected -/
section

/-!
# Connectivity of tetrahedra across shared triangles

Off the projected edges, each point belongs to at least three open
stars. The weight of a containing tetrahedron is therefore locally
constant. Apply this both globally and inside a specified star.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Tower Radial Terminal
open scoped Classical
noncomputable section

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
    {H : P.Rise f} (D : H.Triangulation)

theorem coface_pair (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (t : Overlap D.star 3) :
    {s : Overlap D.star 4 | t.val ⊆ s.val}.ncard =
      if (↑t.val : Set D.V) ⊆ W then 1 else 2 := by
  obtain ⟨x,eq⟩ := D.overlap_point t (by decide)
  have card : {i | x ∈ D.star i}.ncard = 3 := by
    rw [eq, Set.ncard_coe_finset,t.property.1]
  rw [← D.extra_count eq,D.triangle_sides cf charts x card]
  simp only [D.mark_bd bd x,eq]

/-- Move off the projected edges. A triangle lies in at least one
tetrahedron by the incidence count, and a larger support is already full. -/
theorem point_coface (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (x : H.B.X) : ∃ s : Overlap D.star 4, ∀ i, x ∈ D.star i → i ∈ s.val := by
  obtain ⟨v,aff⟩ := D.project_cells
  obtain ⟨y,⟨_,off⟩,keep⟩ := (H.interior_lines_dense cf charts
    (fun p : D.V × D.V => v p.1) (fun p => v p.2 - v p.1)).inter_nhds_nonempty (D.stars_near x)
  suffices ∃ s : Overlap D.star 4, {i | y ∈ D.star i} ⊆ (↑s.val : Set D.V) by
    obtain ⟨s,hs⟩ := this
    exact ⟨s,fun i hi => hs (keep i hi)⟩
  rcases (D.off_edges aff off).eq_or_lt with card|lt
  · obtain ⟨t,ht⟩ := D.simplex y Subset.rfl card.symm
    obtain ⟨W,bd⟩ := D.boundary
    have pos : 0 < {s : Overlap D.star 4 | t.val ⊆ s.val}.ncard := by
      rw [D.coface_pair cf charts bd]
      split <;> decide
    obtain ⟨s,hs⟩ := (Set.ncard_pos (toFinite _)).mp pos
    exact ⟨s,ht.symm.subset.trans (Finset.coe_subset.mpr hs)⟩
  have le := D.dim (D.e.symm y)
  rw [← D.support_eq y] at le
  obtain ⟨s,eq⟩ := D.simplex y Subset.rfl (le.antisymm lt)
  exact ⟨s,eq.symm.subset⟩

theorem vertex_cofaces (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (v : D.V) : ∃ t : Overlap D.star 4, v ∈ t.val := by
  obtain ⟨x,hx⟩ := D.asLoop.star_nonempty v
  obtain ⟨s,h⟩ := D.point_coface cf charts x
  exact ⟨s,h v hx⟩

theorem constant_on_stars {Y : Type*} (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (M : Set D.V) (small : M.ncard ≤ 3)
    (op : IsOpen {x | M ⊆ {k | x ∈ D.star k}})
    (conn : IsPreconnected {x | M ⊆ {k | x ∈ D.star k}})
    (w : ∀ s : Overlap D.star 4, M ⊆ (↑s.val : Set D.V) → Y)
    (same : ∀ i hi j hj, ∀ t : Overlap D.star 3, M ⊆ (↑t.val : Set D.V) →
      t.val ⊆ i.val → t.val ⊆ j.val → w i hi = w j hj) :
    ∀ i hi j hj, w i hi = w j hj := by
  classical
  obtain ⟨v,aff⟩ := D.project_cells
  let a := fun p : D.V × D.V => v p.1
  let b := fun p : D.V × D.V => v p.2 - v p.1
  let G := {x : H.B.X | x ∈ H.interiorSet ∧
    ¬ ∃ p : D.V × D.V, ∃ t : ℝ, P.e (H.r.q x) = a p + t • b p}
  let A := {x | M ⊆ {k | x ∈ D.star k}} ∩ G
  letI : PreconnectedSpace ↥A := isPreconnected_iff_preconnectedSpace.mp
    (H.patch_lines cf charts op conn a b)
  choose p hp using D.point_coface cf charts
  let W (x : A) := w (p x) (fun _ hk => hp x _ (x.property.1 hk))
  have lc : IsLocallyConstant W := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨T,inc,sub,card⟩ :=
      Set.exists_subsuperset_card_eq x.property.1 small (D.off_edges aff x.property.2.2)
    obtain ⟨t,eq⟩ := D.simplex x.val sub card
    subst T
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (D.stars_near x.val)] with y hy
    have ht (k) (hk : k ∈ t.val) : x.val ∈ D.star k := sub hk
    exact same _ _ _ _ t inc (fun k hk => hp y _ (hy _ (ht k hk)))
      (fun k hk => hp x _ (ht k hk))
  have hit (s hs) : w s hs ∈ range W := by
    obtain ⟨x,hx⟩ := s.property.2
    have dense : Dense G := H.interior_lines_dense cf charts a b
    obtain ⟨y,hg,hy⟩ := dense.inter_nhds_nonempty (D.stars_near x)
    have sub : s.val ⊆ (p y).val := fun k hk => hp y k (hy k (hx k hk))
    have eq : s = p y := Subtype.ext (Finset.eq_of_subset_of_card_le sub
      (by rw [s.property.1,(p y).property.1]))
    subst s
    exact ⟨⟨y,fun k hk => hy k (hx k (hs hk)),hg⟩,rfl⟩
  intro i hi j hj
  obtain ⟨x,hx⟩ := hit i hi
  obtain ⟨y,hy⟩ := hit j hj
  exact hx.symm.trans ((lc.apply_eq_of_preconnectedSpace x y).trans hy)

theorem tetra_connected (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∀ w : Overlap D.star 4 → Bit,
      (∀ i j, (∃ t : Overlap D.star 3, t.val ⊆ i.val ∧ t.val ⊆ j.val) → w i = w j) →
      ∀ i j, w i = w j := by
  classical
  intro w same i j
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  have : ConnectedSpace H.B.X := H.last.connected H.cg
  apply D.constant_on_stars cf charts ∅ (by simp) (by simp) (by simp [isPreconnected_univ])
    (fun s _ => w s) (fun i _ j _ t _ a b => same i j ⟨t,a,b⟩)
    i (empty_subset _) j (empty_subset _)

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
end

/-! ## PunctureBase -/
section

/-!
# Sections of coverings

The property used on punctured charts only asks for a continuous
section of each surjective covering. It is invariant under homeomorphisms.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

def LocalTrivial (X : Type) [TopologicalSpace X] : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (p : Y → X), IsCoveringMap p → Surjective p →
    ∃ s : X → Y, Continuous s ∧ ∀ x, p (s x) = x

namespace LocalTrivial
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

theorem homeomorph (h : LocalTrivial X) (e : X ≃ₜ Z) : LocalTrivial Z := by
  intro Y _ p cov onto
  obtain ⟨s,cs,sec⟩ := h _ (cov.homeomorph_comp e.symm) (e.symm.surjective.comp onto)
  refine ⟨s ∘ e.symm,cs.comp e.symm.continuous,fun z => e.symm.injective ?_⟩
  exact sec _

theorem contractible [ContractibleSpace X] : LocalTrivial X := by
  intro Y _ p cov onto
  exact Tower.contractible_lift cov onto id continuous_id

end LocalTrivial
end
end WeakSakuma
end
end

/-! ## StarLocal -/
section

/-!
# Local exactness from a punctured neighborhood

High values of the vertex coordinate cut out a small neighborhood.
Its sectors are connected, and every incident face still reaches it.
-/

@[expose] public section
namespace WeakSakuma
open Set Function Topology Terminal Filter Metric
noncomputable section

namespace Presentation.Rise.Triangulation
open Radial
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation)

theorem link_exact_of_trivial (local_chart : ∀ p : H.B.X, ∀ U ∈ 𝓝 p,
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ LocalTrivial ↥(W \ {p})) (v : D.V) :
    CoversExact (linkFamily D.star v) := by
  classical
  let p := D.tip v
  have off (k : D.V) (ne : k ≠ v) : p.val k = 0 := ite_eq_right ne
  have pv : p.val v = 1 := ite_eq_left rfl
  have other (x : ↥D.K.points) (ne : x ≠ p) : ∃ i ≠ v, 0 < x.val i := by
    by_contra impossible
    apply ne
    exact Tower.Complex.from_all_but_one x p v fun i h =>
      (le_antisymm (le_of_not_gt fun g => impossible ⟨i,h,g⟩) (D.K.nonneg _ x.property i)).trans
        (off i h).symm
  obtain ⟨W,near,into,loc⟩ := local_chart (D.e p) (D.star v)
    ((D.K.star_open D.e v).mem_nhds (by
      change 0 < (D.e.symm (D.e p)).val v
      rw [D.e.symm_apply_apply,pv]
      exact one_pos))
  let : CompactSpace ↥D.K.points := isCompact_iff_compactSpace.mp D.K.compact
  -- The vertex is the unique maximum of its coordinate, so on the
  -- compact complement of the chart the coordinate stays below one.
  let C := (D.e ⁻¹' interior W)ᶜ
  have c : IsCompact C := (isOpen_interior.preimage D.e.continuous).isClosed_compl.isCompact
  have small : ∀ᶠ t : ℝ in 𝓝 1, ∀ x ∈ C, x.val v < t := by
    apply c.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨k,hk,pos⟩ := other x (by rintro rfl; exact hx (mem_interior_iff_mem_nhds.mpr near))
    have lt : x.val v < 1 := (Finset.single_lt_sum hk (Finset.mem_univ _) (Finset.mem_univ _) pos
      (fun i _ _ => D.K.nonneg _ x.property i)).trans_eq (D.K.total _ x.property)
    exact ((continuous_apply v).comp continuous_snd.subtype_val).continuousAt.eventually_lt
      continuous_fst.continuousAt lt
  obtain ⟨t,hi,ht⟩ := small.exists_lt
  let Y := W \ {D.e p}
  let g := fun y : ↥Y => D.e.symm y.val
  let U (i : LinkVertex D.star v) := {x : ↥D.K.points | t < x.val v ∧ 0 < x.val i.val}
  have has (i) : U i ⊆ range g := by
    intro x hx
    have ne : D.e x ≠ D.e p := fun h => hx.2.ne' (by rw [D.e.injective h,off _ i.property.1])
    exact ⟨⟨D.e x,interior_subset (not_not.mp fun h => hx.1.not_gt (ht x h)),ne⟩,D.e.symm_apply_apply x⟩
  let : TopologicalSpace Bit := ⊥
  let : DiscreteTopology Bit := ⟨rfl⟩
  apply BitCover.exact_on (fun Z => loc Z.proj FiberBundle.isCoveringMap
    (fun y => ⟨⟨y,(0 : Bit)⟩,rfl⟩)) (Subtype.val : ↥Y → H.B.X) _ (fun i => g ⁻¹' U i)
  · exact fun i => ((D.K.star_open D.e v).inter (D.K.star_open D.e i.val)).preimage
      continuous_subtype_val
  · intro y
    obtain ⟨k,hk,h⟩ := other (g y) fun e =>
      y.property.2 ((D.e.apply_symm_apply y.val).symm.trans (congrArg D.e e))
    exact ⟨⟨k,hk,y.val,into y.property.1,h⟩,into y.property.1,h⟩
  · exact fun i y h => ⟨into y.property.1,h.2⟩
  · intro i
    have eg : IsInducing g := D.e.symm.isInducing.comp IsInducing.subtypeVal
    apply eg.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset (has i)]
    exact StarGraph.region_preconnected i.val (fun _ h => h.2) fun _ a _ b _ m =>
      ⟨(lt_min a.1 b.1).trans_le (m v),(lt_min a.2 b.2).trans_le (m i.val)⟩
  rintro i j ⟨x,⟨xv,xi⟩,_,xj⟩
  have nb : {z : D.V → ℝ | t < z v} ∈ 𝓝 p.val :=
    (continuous_apply v).continuousAt (lt_mem_nhds (hi.trans_eq pv.symm))
  obtain ⟨z,hz,m,keep⟩ := D.K.near_face p.property (D.e.symm x).property
    (fun k e => off _ (fun a => xv.ne' (a ▸ e))) nb
  have pos (k) (h : 0 < (D.e.symm x).val k) : 0 < z k :=
    (D.K.nonneg _ m k).lt_of_ne (fun e => h.ne' ((keep k).mp e.symm))
  obtain ⟨y,hy⟩ := has i (show (⟨z,m⟩ : ↥D.K.points) ∈ U i from ⟨hz,pos _ xi⟩)
  exact ⟨y,show g y ∈ U i by rw [hy]; exact ⟨hz,pos _ xi⟩,
    show g y ∈ U j by rw [hy]; exact ⟨hz,pos _ xj⟩⟩

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
end

/-! ## Puncture -/
section

/-!
# Coverings of punctured balls in dimension three

Removing opposite axial rays gives two star-convex open sets. Their
intersection is connected, so lifts agreeing at one point glue to a
section of the covering. In a half-space, removing a boundary point
from the ball leaves a star-convex set.
-/
@[expose] public section
namespace WeakSakuma.LocalTrivial
open Set Topology Function Metric
noncomputable section

section Glue
variable {X Y : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] [TopologicalSpace Y]
    {A B U : Set X} {p : Y → ↥U}

private theorem patch (op : IsOpen A) [ContractibleSpace ↥A] (sub : A ⊆ U)
    (cov : IsCoveringMap p) {x : X} (hx : x ∈ A) {y : Y} (hy : (p y).val = x) :
    ∃ s : X → Y, ContinuousOn s A ∧ s x = y ∧ ∀ z ∈ A, (p (s z)).val = z := by
  letI : LocallyPathConnectedSpace ↥A := op.locPathConnectedSpace
  let f : C(↥A,↥U) := ⟨Set.inclusion sub,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨g,⟨gx,proj⟩,_⟩ := cov.existsUnique_continuousMap_lifts f ⟨x,hx⟩ y (Subtype.ext hy)
  let s := extend (fun z : ↥A => z.val) g (fun _ => y)
  have onA (z : ↥A) : s z.val = g z := Subtype.val_injective.extend_apply _ _ _
  refine ⟨s,?_,(onA ⟨x,hx⟩).trans gx,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact (show A.domRestrict s = g from funext onA).symm ▸ g.continuous
  intro z hz
  rw [show s z = g ⟨z,hz⟩ from onA ⟨z,hz⟩]
  exact congrArg Subtype.val (congrFun proj ⟨z,hz⟩)

theorem of_union (oa : IsOpen A) (ob : IsOpen B)
    [ContractibleSpace ↥A] [ContractibleSpace ↥B] (inter : IsConnected (A ∩ B)) :
    LocalTrivial ↥(A ∪ B) := by
  classical
  intro Y _ p cov onto
  obtain ⟨⟨x,ha,hb⟩,conn⟩ := inter
  obtain ⟨y,hy⟩ := onto ⟨x,Or.inl ha⟩
  obtain ⟨s,cs,sx,ps⟩ := patch oa subset_union_left cov ha (congrArg Subtype.val hy)
  obtain ⟨t,ct,tx,pt⟩ := patch ob subset_union_right cov hb (congrArg Subtype.val hy)
  have same : EqOn s t (A ∩ B) :=
    cov.eqOn_of_comp_eqOn conn (cs.mono inter_subset_left) (ct.mono inter_subset_right)
      (fun z hz => Subtype.ext ((ps z hz.1).trans (pt z hz.2).symm)) ⟨ha,hb⟩ (sx.trans tx.symm)
  let u (z : X) := if z ∈ A then s z else t z
  have sa : EqOn u s A := fun z hz => if_pos hz
  have tb : EqOn u t B := by
    intro z hz
    by_cases h : z ∈ A
    · exact (sa h).trans (same ⟨h,hz⟩)
    exact if_neg h
  refine ⟨(A ∪ B).restrict u,continuousOn_iff_continuous_restrict.mp
    ((cs.congr sa).union_of_isOpen (ct.congr tb) oa ob),?_⟩
  rintro ⟨z,hz⟩
  apply Subtype.ext
  change (p (u z)).val = z
  rcases hz with a|b
  · rw [sa a,ps z a]
  rw [tb b,pt z b]

end Glue

theorem halfBall (x : HalfSpace3) (hx : x.val.2 = 0) {r : ℝ} (hr : 0 < r) :
    LocalTrivial ↥(Metric.ball x r \ {x}) := by
  let U := Metric.ball x r \ {x}
  let E := {z : Plane × ℝ | z ∈ Metric.ball x.val r ∧ 0 ≤ z.2 ∧ z ≠ x.val}
  let c : Plane × ℝ := (x.val.1,r/2)
  have hc : c ∈ E := by
    refine ⟨?_,(half_pos hr).le,fun h => (half_pos hr).ne' ((congrArg Prod.snd h).trans hx)⟩
    simp only [c,mem_ball,Prod.dist_eq,dist_self,hx,Real.dist_eq,sub_zero,
      abs_of_pos (half_pos hr)]
    exact max_lt hr (half_lt_self hr)
  have cv : StarConvex ℝ c E := by
    intro y hy a b ha hb hab
    rcases ha.eq_or_lt with h|h
    · subst a
      rw [zero_add] at hab
      simp only [hab,zero_smul,zero_add,one_smul]
      exact hy
    have height : 0 < (a • c + b • y).2 :=
      add_pos_of_pos_of_nonneg (mul_pos h (half_pos hr)) (mul_nonneg hb hy.2.1)
    exact ⟨convex_ball _ _ hc.1 hy.1 ha hb hab,height.le,
      fun eq => height.ne' ((congrArg Prod.snd eq).trans hx)⟩
  letI : ContractibleSpace ↥E := cv.contractibleSpace ⟨c,hc⟩
  let v : ↥U → Plane × ℝ := fun y => y.val.val
  have emb : IsEmbedding v := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have eq : range v = E := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.property.1,y.val.property,fun h => y.property.2 (Subtype.ext h)⟩
    rintro ⟨hb,hz,ne⟩
    exact ⟨⟨⟨z,hz⟩,hb,fun h => ne (congrArg Subtype.val h)⟩,rfl⟩
  intro Y _ p cov onto
  have h : LocalTrivial ↥E := by apply contractible
  exact homeomorph h (emb.toHomeomorph.trans (Homeomorph.setCongr eq)).symm p cov onto

private def slit (x : R3) (r t : ℝ) : Set R3 :=
  Metric.ball x r ∩ {y | y.2 ≠ x.2 ∨ 0 < t * (y.1-x.1)}

private theorem slit_open (x : R3) (r t : ℝ) : IsOpen (slit x r t) :=
  isOpen_ball.inter ((isOpen_ne_fun continuous_snd continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul (continuous_fst.sub continuous_const))))

private theorem slit_contractible (x : R3) {r t : ℝ} (nt : t ≠ 0) (ht : |t| < r) :
    ContractibleSpace ↥(slit x r t) := by
  let c : R3 := (x.1+t,x.2)
  have hc : c ∈ slit x r t := by
    refine ⟨?_,Or.inr ?_⟩
    · simp only [c,mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_left]
      exact max_lt ht ((abs_nonneg _).trans_lt ht)
    change 0 < t * (x.1+t-x.1)
    rw [add_sub_cancel_left]
    exact mul_self_pos.mpr nt
  refine StarConvex.contractibleSpace (x := c) ?_ ⟨c,hc⟩
  intro y hy a b ha hb hab
  refine ⟨convex_ball _ _ hc.1 hy.1 ha hb hab,?_⟩
  rcases hb.eq_or_lt with h|h
  · subst b
    rw [add_zero] at hab
    rw [hab,one_smul,zero_smul,add_zero]
    exact hc.2
  rcases hy.2 with off|side
  · left
    intro eq
    have zero : b • (y.2 - x.2) = 0 := by
      rw [smul_sub,sub_eq_zero]
      apply add_left_cancel (a := a • x.2)
      rw [← add_smul,hab,one_smul]
      exact eq
    exact off (sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_left h.ne'))
  right
  change 0 < t * (a * (x.1+t) + b * y.1 - x.1)
  have formula : t * (a * (x.1+t) + b * y.1 - x.1) =
      a * (t*t) + b * (t*(y.1-x.1)) := by
    rw [eq_sub_of_add_eq hab]
    ring
  rw [formula]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mul_self_nonneg _)) (mul_pos h side)

private theorem off_axis (x : R3) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball x r ∩ {y : R3 | y.2 ≠ x.2}) := by
  let f : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ Plane)
  let g : R3 →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ Plane)
  let A := Metric.ball x r ∩ {z : R3 | x.2.1 < z.2.1}
  let B := Metric.ball x r ∩ {z : R3 | x.2.2 < z.2.2}
  let C := Metric.ball x r ∩ {z : R3 | z.2.1 < x.2.1}
  let D := Metric.ball x r ∩ {z : R3 | z.2.2 < x.2.2}
  have ca : IsPreconnected A :=
    ((convex_ball x r).inter (convex_halfSpace_gt f.isLinear x.2.1)).isPreconnected
  have cb : IsPreconnected B :=
    ((convex_ball x r).inter (convex_halfSpace_gt g.isLinear x.2.2)).isPreconnected
  have cc : IsPreconnected C :=
    ((convex_ball x r).inter (convex_halfSpace_lt f.isLinear x.2.1)).isPreconnected
  have cd : IsPreconnected D :=
    ((convex_ball x r).inter (convex_halfSpace_lt g.isLinear x.2.2)).isPreconnected
  let y (a b : ℝ) : R3 := (x.1,x.2.1+a,x.2.2+b)
  have close (a b : ℝ) (ha : |a| < r) (hb : |b| < r) : y a b ∈ Metric.ball x r := by
    simp only [y,mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_left]
    exact max_lt hr (max_lt ha hb)
  have hp := half_pos hr
  have pos : |r/2| < r := by rw [abs_of_pos hp]; exact half_lt_self hr
  have neg : |-(r/2)| < r := by rw [abs_neg]; exact pos
  have ab : IsPreconnected (A ∪ B) := ca.union (y (r/2) (r/2))
    ⟨close _ _ pos pos,lt_add_of_pos_right _ hp⟩
    ⟨close _ _ pos pos,lt_add_of_pos_right _ hp⟩ cb
  have cd' : IsPreconnected (C ∪ D) := cc.union (y (-(r/2)) (-(r/2)))
    ⟨close _ _ neg neg,add_lt_of_neg_right _ (neg_lt_zero.mpr hp)⟩
    ⟨close _ _ neg neg,add_lt_of_neg_right _ (neg_lt_zero.mpr hp)⟩ cd
  have mix : y (r/2) (-(r/2)) ∈ (A ∪ B) ∩ (C ∪ D) :=
    ⟨Or.inl ⟨close _ _ pos neg,lt_add_of_pos_right _ hp⟩,
      Or.inr ⟨close _ _ pos neg,add_lt_of_neg_right _ (neg_lt_zero.mpr hp)⟩⟩
  have eq : Metric.ball x r ∩ {z : R3 | z.2 ≠ x.2} = (A ∪ B) ∪ (C ∪ D) := by
    ext z
    constructor
    · rintro ⟨hz,n⟩
      rcases lt_trichotomy z.2.1 x.2.1 with l|e|g'
      · exact Or.inr (Or.inl ⟨hz,l⟩)
      · rcases lt_or_gt_of_ne (show z.2.2 ≠ x.2.2 from fun h => n (Prod.ext e h)) with l|g'
        · exact Or.inr (Or.inr ⟨hz,l⟩)
        exact Or.inl (Or.inr ⟨hz,g'⟩)
      exact Or.inl (Or.inl ⟨hz,g'⟩)
    rintro ((⟨hz,h⟩|⟨hz,h⟩)|(⟨hz,h⟩|⟨hz,h⟩))
    · exact ⟨hz,fun e => (ne_of_gt h) (congrArg Prod.fst e)⟩
    · exact ⟨hz,fun e => (ne_of_gt h) (congrArg Prod.snd e)⟩
    · exact ⟨hz,fun e => (ne_of_lt h) (congrArg Prod.fst e)⟩
    exact ⟨hz,fun e => (ne_of_lt h) (congrArg Prod.snd e)⟩
  rw [eq]
  exact ⟨⟨_,Or.inl mix.1⟩,ab.union _ mix.1 mix.2 cd'⟩

theorem ball (x : R3) {r : ℝ} (hr : 0 < r) :
    LocalTrivial ↥(Metric.ball x r \ {x}) := by
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have lt : |t| < r := by rw [abs_of_pos ht]; exact half_lt_self hr
  letI : ContractibleSpace ↥(slit x r t) := slit_contractible x ht.ne' lt
  letI : ContractibleSpace ↥(slit x r (-t)) := slit_contractible x (neg_ne_zero.mpr ht.ne')
    (by rw [abs_neg]; exact lt)
  have union : Metric.ball x r \ {x} = slit x r t ∪ slit x r (-t) := by
    ext y
    constructor
    · rintro ⟨hy,n⟩
      rcases lt_trichotomy y.1 x.1 with l|e|g
      · exact Or.inr ⟨hy,Or.inr (mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht) (sub_neg.mpr l))⟩
      · exact Or.inl ⟨hy,Or.inl (fun k => n (Prod.ext e k))⟩
      exact Or.inl ⟨hy,Or.inr (mul_pos ht (sub_pos.mpr g))⟩
    have avoid (a : ℝ) (h : y ∈ slit x r a) : y ≠ x := by
      rintro rfl
      simpa using h.2
    exact fun h => h.elim (fun h => ⟨h.1,avoid _ h⟩) (fun h => ⟨h.1,avoid _ h⟩)
  have inter : slit x r t ∩ slit x r (-t) =
      Metric.ball x r ∩ {y : R3 | y.2 ≠ x.2} := by
    ext y
    simp only [slit,mem_inter_iff,mem_setOf_eq,neg_mul,neg_pos]
    grind
  rw [union]
  intro Y _ p cov onto
  exact of_union (slit_open x r t) (slit_open x r (-t))
    (by rw [inter]; exact off_axis x hr) p cov onto

end
end WeakSakuma.LocalTrivial
end
end

/-! ## LocalTrivialChart -/
section

/-!
# Local sections around a deleted point at the top level
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Topology Radial
noncomputable section
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
  (H : P.Rise f)

theorem local_trivial (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (p : H.B.X) (U : Set H.B.X) (u : U ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ LocalTrivial ↥(W \ {p}) := by
  by_cases inside : p ∈ H.interiorSet
  · obtain ⟨e,src,_⟩ := P.local_projection cf H.r.q p inside
    obtain ⟨W,mem,sub,r,hr,⟨g⟩⟩ := puncture_patch e p src U u
    refine ⟨W,mem,sub,?_⟩
    intro Y _ q cov onto
    exact LocalTrivial.homeomorph (X := ↥(Metric.ball (e p) r \ {e p}))
      (by intro Z _ t ht st; exact LocalTrivial.ball (e p) hr t ht st) g q cov onto
  obtain ⟨e,src,bd⟩ := charts p inside
  obtain ⟨W,mem,sub,r,hr,⟨g⟩⟩ := puncture_patch e p src U u
  refine ⟨W,mem,sub,?_⟩
  intro Y _ q cov onto
  exact LocalTrivial.homeomorph (X := ↥(Metric.ball (e p) r \ {e p}))
    (by intro Z _ t ht st; exact LocalTrivial.halfBall (e p) ((bd p src).mp inside) hr t ht st) g q cov onto

end
end WeakSakuma.Presentation.Rise
end
end

/-! ## StarExact -/
section

/-!
# Exact transition cocycles on every vertex link
-/

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Topology Radial
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation)

theorem link_exact (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) :
    Terminal.CoversExact (Terminal.linkFamily D.star v) :=
  D.link_exact_of_trivial (H.local_trivial cf charts) v

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## LinkLower -/
section

/-!
# Counting the vertices of a numbered nerve

Each singleton overlap is the index of a nonempty open set.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function Module
noncomputable section

namespace Numbered
variable {I X : Type} {W : I → Set X} (N : Numbered W)

theorem link_chi (ne : ∀ i, (W i).Nonempty) :
    (Nat.card (Overlap W 1) : ℤ) - Nat.card (Overlap W 2) + Nat.card (Overlap W 3) = N.sk.chi := by
  let g : I → Overlap W 1 := fun i =>
    ⟨{i},Finset.card_singleton _,by
      obtain ⟨x,hx⟩ := ne i
      exact ⟨x,by simpa using hx⟩⟩
  have bij : Bijective g := by
    refine ⟨fun _ _ e => Finset.singleton_injective (congrArg Subtype.val e),?_⟩
    intro a
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp a.property.1
    exact ⟨i,Subtype.ext hi.symm⟩
  rw [← Nat.card_congr (N.v.trans (Equiv.ofBijective g bij)),← Nat.card_congr N.E,
    ← Nat.card_congr N.T,Nat.card_fin,Nat.card_fin,Nat.card_fin]
  rfl

end Numbered

end
end WeakSakuma.Terminal
end
end

/-! ## VertexDual -/
section

/-!
# Incidence in a vertex link

An incident tetrahedron gives a link triangle. An incident triangle
gives a link edge, and deleting the vertex preserves the two inclusions.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
open scoped Classical
noncomputable section
variable {V X : Type} (U : V → Set X) (v : V)
  (N : Numbered (linkFamily U v))

def vertex_faces : {s : Overlap U 4 // v ∈ s.val} ≃ Fin N.sk.f :=
  (Equiv.ofBijective (Overlap.dropVertex U v (k := 3))
    ⟨Overlap.drop_inj U v,Overlap.drop_surj U v (by decide)⟩).trans
    N.T.symm

def vertex_edges : {s : Overlap U 3 // v ∈ s.val} ≃ Fin N.sk.e :=
  (Equiv.ofBijective (Overlap.dropVertex U v (k := 2))
    ⟨Overlap.drop_inj U v,Overlap.drop_surj U v (by decide)⟩).trans
    N.E.symm

theorem vertex_sides (a : {s : Overlap U 3 // v ∈ s.val})
    (b : {s : Overlap U 4 // v ∈ s.val}) :
    vertex_edges U v N a ∈ N.sk.sidesOf (vertex_faces U v N b) ↔ a.val.val ⊆ b.val.val := by
  rw [N.sides]
  simp only [vertex_edges,vertex_faces,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact Overlap.drop_sub U v

theorem incident_count (t : {s : Overlap U 3 // v ∈ s.val}) :
    (Finset.univ.filter fun a => vertex_edges U v N t ∈ N.sk.sidesOf a).card =
      {s : Overlap U 4 | t.val.val ⊆ s.val}.ncard := by
  have inc (s : Overlap U 4) (hs : t.val.val ⊆ s.val) : v ∈ s.val := hs t.property
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun s hs => vertex_faces U v N ⟨s,inc s hs⟩) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (vertex_sides U v N t _).mpr hs
  · intro s r hs hr e
    exact congrArg Subtype.val ((vertex_faces U v N).injective e)
  intro a ha
  obtain ⟨s,rfl⟩ := (vertex_faces U v N).surjective a
  simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at ha
  exact ⟨s.val,(vertex_sides U v N t s).mp ha,rfl⟩

end
end WeakSakuma.Terminal
end
end

/-! ## BoundaryRank -/
section

/-!
# Boundary ranks without a choice of connected components

A vertex cocycle is constant on every triangle. Give each triangle that
constant as coefficient. Even incidence at each edge makes the resulting
chain a cycle. When the triangles cover the vertices the map is injective,
so the Euler count is at most twice the dimension of the cycle space.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Module
noncomputable section
variable (S : Skeleton)

/-- Dimension of the space of triangle cycles in the two-skeleton. -/
def b₂ := finrank Bit (LinearMap.ker S.d₁.dualMap)

/-- Assign each triangle the input value at a chosen vertex. -/
def vertexChain : Vec S.v →ₗ[Bit] Dual Bit (Vec S.f) :=
  ∑ t, (readBit (S.left (S.i t))).smulRight (readBit t)

theorem vertexChain_eval (x : Vec S.v) (y : Vec S.f) :
    S.vertexChain x y = ∑ t, x (S.left (S.i t)) * y t := by
  rw [vertexChain,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

theorem vertexChain_atom (x : Vec S.v) (t : Fin S.f) :
    S.vertexChain x (atom t) = x (S.left (S.i t)) := by
  rw [vertexChain_eval]
  simp [atom,Pi.basisFun_apply,Pi.single_apply]

theorem vertex_constant {x : Vec S.v} (h : x ∈ LinearMap.ker S.d₀) (a : Fin S.e) :
    x (S.left a) = x (S.right a) := by
  exact cancel_bit (congrFun (LinearMap.mem_ker.mp h) a)

theorem triangle_constant_on (tri : S.Triangles) {x : Vec S.v} {t : Fin S.f}
    (h : ∀ i ∈ S.sidesOf t, x (S.left i) = x (S.right i)) {a : Fin S.e} (ha : a ∈ S.sidesOf t) :
    x (S.left (S.i t)) = x (S.left a) := by
  have ends {i u v} (e : S.Ends i u v) (m : i ∈ S.sidesOf t) : x (S.left i) = x u ∧ x (S.left i) = x v := by
    have eq := h i m
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,eq⟩
    exact ⟨eq,rfl⟩
  obtain ⟨u,v,w,e,f,g⟩ := tri t
  simp only [sidesOf,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · rfl
  · exact (ends e (by simp [sidesOf])).2.trans (ends f (by simp [sidesOf])).1.symm
  exact (ends e (by simp [sidesOf])).1.trans (ends g (by simp [sidesOf])).2.symm

theorem triangle_constant (tri : S.Triangles) {x : Vec S.v} (h : x ∈ LinearMap.ker S.d₀)
    {t : Fin S.f} {a : Fin S.e} (ha : a ∈ S.sidesOf t) :
    x (S.left (S.i t)) = x (S.left a) :=
  S.triangle_constant_on tri (fun i _ => S.vertex_constant h i) ha

/-- At each edge all nonzero summands agree, and the number of
incident triangles is even. -/
theorem vertexChain_cycle (tri : S.Triangles) (dis : S.Distinct)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
    {x : Vec S.v} (h : x ∈ LinearMap.ker S.d₀) :
    S.vertexChain x ∈ LinearMap.ker S.d₁.dualMap := by
  apply LinearMap.mem_ker.mpr
  apply (Pi.basisFun Bit (Fin S.e)).ext
  intro a
  change S.vertexChain x (S.d₁ (atom a)) = 0
  rw [vertexChain_eval]
  have inc (t : Fin S.f) : x (S.left (S.i t)) * S.d₁ (atom a) t =
      if a ∈ S.sidesOf t then x (S.left a) else 0 := by
    rw [side_bit dis]
    split
    · rename_i ha
      rw [mul_one,S.triangle_constant tri h ha]
    rw [mul_zero]
  simp only [inc,← Finset.sum_filter,Finset.sum_const]
  obtain ⟨k,eq⟩ := even a
  rw [eq,add_smul,ZModModule.add_self]

/-- The triangle chain determines the original cocycle if every
vertex belongs to an edge and every edge lies on a triangle. -/
theorem vertexChain_inj (tri : S.Triangles)
    (cover : ∀ v, ∃ i, v = S.left i ∨ v = S.right i)
    (faces : ∀ i, ∃ t, i ∈ S.sidesOf t) :
    Set.InjOn S.vertexChain (LinearMap.ker S.d₀ : Set (Vec S.v)) := by
  intro x hx y hy eq
  funext v
  obtain ⟨i,hv⟩ := cover v
  obtain ⟨t,ht⟩ := faces i
  have e := DFunLike.congr_fun eq (atom t)
  rw [vertexChain_atom,vertexChain_atom,S.triangle_constant tri hx ht,
    S.triangle_constant tri hy ht] at e
  rcases hv with rfl|rfl
  · exact e
  rw [← S.vertex_constant hx i,← S.vertex_constant hy i,e]

/-- Euler's formula with the defect of exactness displayed explicitly. -/
theorem chi_defect :
    S.chi + (finrank Bit (LinearMap.ker S.d₁) : ℤ) =
      (finrank Bit (LinearMap.ker S.d₀) : ℤ) + S.b₂ + finrank Bit (LinearMap.range S.d₀) := by
  have dim := S.d₁.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq,
    finrank_pi,Fintype.card_fin] at dim
  have edge := S.edgeRank
  have vert := S.vertexRank
  unfold chi b₂
  omega

theorem exact_lower (ex : S.AllExact) (i : Fin S.v) : 1 + (S.b₂ : ℤ) ≤ S.chi := by
  have e := S.chi_defect
  have bound := Submodule.finrank_mono (S.allExact_iff.mp ex)
  have v := S.vertex_lower i
  omega

/-- On a closed link the constant vertex cochain gives the nonzero cycle
of all its triangles. -/
theorem closed_cycle (tri : S.Triangles) (dis : S.Distinct)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
    (t : Fin S.f) : 0 < S.b₂ := by
  have h : (fun _ => (1 : Bit)) ∈ LinearMap.ker S.d₀ := by
    apply LinearMap.mem_ker.mpr
    funext a
    exact ZModModule.add_self 1
  refine (Module.finrank_pos_iff_exists_ne_zero (R := Bit) (M := ↥(LinearMap.ker S.d₁.dualMap))).mpr ?_
  refine ⟨⟨_,S.vertexChain_cycle tri dis even h⟩,fun e => (one_ne_zero : (1 : Bit) ≠ 0) ?_⟩
  exact (S.vertexChain_atom (fun _ => 1) t).symm.trans
    (DFunLike.congr_fun (congrArg Subtype.val e) (atom t))

variable (tri : S.Triangles) (dis : S.Distinct)
    (cover : ∀ v, ∃ i, v = S.left i ∨ v = S.right i)
    (faces : ∀ i, ∃ t, i ∈ S.sidesOf t)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
include tri dis cover faces even

theorem boundary_vertex_rank : finrank Bit (LinearMap.ker S.d₀) ≤ S.b₂ := by
  let f := (S.vertexChain.domRestrict (LinearMap.ker S.d₀)).codRestrict
    (LinearMap.ker S.d₁.dualMap) (fun x => S.vertexChain_cycle tri dis even x.property)
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (S.vertexChain_inj tri cover faces x.property y.property (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective inj

end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## LinkEuler -/
section

/-!
# Euler lower bound summed over the vertex links

The contribution of an interior vertex is at least two and that of a
boundary vertex is at least one. Counting flags converts the resulting
sum to a bound on the numbers of edges, triangles and tetrahedra.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

theorem link_euler {V X : Type} [Fintype V] (U : V → Set X) (W : Set V)
    (ex : ∀ v, CoversExact (linkFamily U v))
    (tet : ∀ v, ∃ s : Overlap U 4, v ∈ s.val)
    (pair : ∀ v : V, v ∉ W → ∀ t : Overlap U 3, v ∈ t.val →
      {s : Overlap U 4 | t.val ⊆ s.val}.ncard = 2) :
    2 * (Nat.card V : ℤ) - W.ncard ≤ 2 * Nat.card (Overlap U 2) -
      3 * Nat.card (Overlap U 3) + 4 * Nat.card (Overlap U 4) := by
  classical
  have each (v : V) : 2 - (if v ∈ W then (1:ℤ) else 0) ≤
      Nat.card (Overlap (linkFamily U v) 1) - Nat.card (Overlap (linkFamily U v) 2) +
      Nat.card (Overlap (linkFamily U v) 3) := by
    obtain ⟨s,hs⟩ := tet v
    obtain ⟨N⟩ := numbered (linkFamily U v) (fun i => i.property.2)
    let t := vertex_faces U v N ⟨s,hs⟩
    let i := N.sk.left (N.sk.i t)
    have bound := N.sk.exact_lower (N.nerve.exact_of_equiv N.v (ex v)) i
    rw [N.link_chi (fun i => i.property.2)]
    by_cases m : v ∈ W
    · rw [if_pos m]
      omega
    rw [if_neg m]
    have even (a : Fin N.sk.e) : Even (Finset.univ.filter fun b => a ∈ N.sk.sidesOf b).card := by
      obtain ⟨e,rfl⟩ := (vertex_edges U v N).surjective a
      rw [incident_count,pair v m e.val e.property]
      decide
    have pos := N.sk.closed_cycle N.tri N.dis even t
    omega
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  have w : (Finset.univ.filter (fun i => i ∈ W)).card = W.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_boole,w,Finset.sum_add_distrib,Finset.sum_sub_distrib] at all
  have one := sum_links U 1 (by decide)
  have two := sum_links U 2 (by decide)
  have three := sum_links U 3 (by decide)
  rw [one,two,three] at all
  rw [Nat.card_eq_fintype_card]
  norm_num at all ⊢
  simpa only [mul_comm (Fintype.card V : ℤ)] using all

end
end WeakSakuma.Terminal
end
end

/-! ## FaceCount -/
section

/-!
# Counting tetrahedron and triangle incidences

Each tetrahedron has four triangular faces. A triangle on the full
boundary subcomplex is counted once, and every other triangle twice.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

variable {V X : Type} (U : V → Set X)

theorem overlap_restrict (W : Set V) (k : ℕ) :
    {t : Overlap U k | (↑t.val : Set V) ⊆ W}.ncard =
      Nat.card (Overlap (fun v : ↥W => U v.val) k) := by
  rw [show {t : Overlap U k | (↑t.val : Set V) ⊆ W} = range (includeFace U W) by
    ext t; exact (include_range U W t).symm]
  exact Set.ncard_range_of_injective (includeFace U W).injective

theorem overlap_faces {k n : ℕ} (s : Overlap U n) :
    {t : Overlap U k | t.val ⊆ s.val}.ncard = n.choose k := by
  classical
  have eq : {t : Overlap U k | t.val ⊆ s.val}.ncard =
      (↑(s.val.powersetCard k) : Set (Finset V)).ncard := by
    refine Set.ncard_congr (fun t _ => t.val) (fun t ht =>
      Finset.mem_powersetCard.mpr ⟨ht,t.property.1⟩) (fun _ _ _ _ h => Subtype.ext h) ?_
    intro a ha
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨x,h⟩ := s.property.2
    exact ⟨⟨a,card,x,fun i hi => h i (sub hi)⟩,sub,rfl⟩
  rw [eq,Set.ncard_coe_finset,Finset.card_powersetCard,s.property.1]

private theorem flags_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x : α, if p x then (1:ℤ) else 0) = ({x | p x}.ncard : ℤ) := by
  rw [Finset.sum_boole,← Set.ncard_coe_finset]
  congr 2
  ext i
  simp

open scoped Classical in
theorem face_count [Fintype V] (W : Set V)
    (pair : ∀ t : Overlap U 3, {s : Overlap U 4 | t.val ⊆ s.val}.ncard =
      if (↑t.val : Set V) ⊆ W then 1 else 2) :
    4 * (Nat.card (Overlap U 4) : ℤ) + Nat.card (Overlap (fun v : ↥W => U v.val) 3) =
      2 * Nat.card (Overlap U 3) := by
  classical
  have byTet (s : Overlap U 4) :
      (∑ t : Overlap U 3, if t.val ⊆ s.val then (1:ℤ) else 0) = 4 := by
    rw [flags_card,overlap_faces]
    decide
  have byTri (t : Overlap U 3) :
      (∑ s : Overlap U 4, if t.val ⊆ s.val then (1:ℤ) else 0) +
        (if (↑t.val : Set V) ⊆ W then 1 else 0) = 2 := by
    rw [flags_card,pair]
    split <;> decide
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => byTri t)
  rw [Finset.sum_add_distrib,Finset.sum_comm,flags_card,overlap_restrict] at eq
  simp_rw [byTet] at eq
  rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,nsmul_eq_mul,
    nsmul_eq_mul,mul_comm,mul_comm _ (2:ℤ)] at eq
  simpa only [Nat.card_eq_fintype_card] using eq

end
end WeakSakuma.Terminal
end
end

/-! ## RelativeRank -/
section

/-!
# The terminal cycle space and the boundary cycle space

Send a choice of tetrahedra and a boundary cycle to their sum as
triangle chains. On the kernel the tetrahedron coefficients agree
across adjacent tetrahedra. There is at most one dimension of relations.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Function Set Module
noncomputable section
attribute [-instance] AddSubgroupClass.instZModModule
variable {I : Type} [Fintype I] {S B : Skeleton}

structure RelativeRows (S B : Skeleton) (I : Type) [Fintype I] where
  rows : Vec S.f →ₗ[Bit] Bits I
  bd : Vec S.f →ₗ[Bit] Vec B.f
  onto : Surjective bd
  cycles : ∀ x, rows (S.d₁ x) = 0
  chain : ∀ x, ∃ y, bd (S.d₁ x) = B.d₁ y
  constant : ∀ w : I → Bit, (∀ i j, (∃ t : Fin S.f, rows (atom t) = atom i + atom j ∧
    bd (atom t) = 0) → w i = w j) → ∀ i j, w i = w j

namespace RelativeRows
variable (A : RelativeRows S B I)
abbrev Chains (B : Skeleton) (I : Type) := Dual Bit (Bits I) × LinearMap.ker B.d₁.dualMap

def combine : Chains B I →ₗ[Bit] Dual Bit (Vec S.f) :=
  A.rows.dualMap.coprod (A.bd.dualMap.comp (LinearMap.ker B.d₁.dualMap).subtype)

theorem image : LinearMap.range A.combine ≤ LinearMap.ker S.d₁.dualMap := by
  rintro _ ⟨⟨u,v⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  change u (A.rows (S.d₁ x)) + v.val (A.bd (S.d₁ x)) = 0
  obtain ⟨y,eq⟩ := A.chain x
  rw [A.cycles,eq,map_zero,zero_add]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp v.property) y

theorem common (a : LinearMap.ker A.combine) (i j : I) :
    a.val.1 (atom i) = a.val.1 (atom j) := by
  refine A.constant (fun i => a.val.1 (atom i)) ?_ i j
  rintro k l ⟨t,eq,no⟩
  have h : a.val.1 (A.rows (atom t)) + a.val.2.val (A.bd (atom t)) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp a.property) _
  rw [eq,no,map_zero,add_zero,map_add] at h
  exact cancel_bit h

theorem kernel [Nonempty I] : finrank Bit (LinearMap.ker A.combine) ≤ 1 := by
  let i := Classical.arbitrary I
  let ev : LinearMap.ker A.combine →ₗ[Bit] Bit :=
    { toFun := fun a => a.val.1 (atom i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Injective ev := by
    intro a b e
    have first : a.val.1 = b.val.1 := (Pi.basisFun Bit I).ext fun j =>
      (A.common a j i).trans (e.trans (A.common b i j))
    have second (x : LinearMap.ker A.combine) :
        A.bd.dualMap x.val.2.val = - A.rows.dualMap x.val.1 :=
      eq_neg_of_add_eq_zero_right (LinearMap.mem_ker.mp x.property)
    refine Subtype.ext (Prod.ext first (Subtype.ext
      (LinearMap.dualMap_injective_of_surjective A.onto ?_)))
    rw [second,second,first]
  simpa using LinearMap.finrank_le_finrank_of_injective inj

include A in
theorem lower [Nonempty I] (ex : S.AllExact) (ne : Nonempty (Fin S.v)) :
    (B.b₂ : ℤ) ≤ S.chi - Nat.card I := by
  obtain ⟨i⟩ := ne
  have rank := LinearMap.finrank_range_add_finrank_ker (K := Bit) (V := Chains B I) (V₂ := Dual Bit (Vec S.f)) A.combine
  change _ + _ = finrank Bit (Dual Bit (Bits I) × LinearMap.ker B.d₁.dualMap) at rank
  haveI : Module.Free Bit ↥B.d₁.dualMap.ker :=
    Module.Free.of_divisionRing Bit ↥B.d₁.dualMap.ker
  have prod := Module.finrank_prod (R := Bit) (M := Dual Bit (Bits I)) (M' := ↥B.d₁.dualMap.ker)
  erw [prod,Subspace.dual_finrank_eq,finrank_pi] at rank
  have le : finrank Bit (LinearMap.range A.combine) ≤ S.b₂ := Submodule.finrank_mono A.image
  have one := A.kernel
  have e := S.exact_lower ex i
  rw [Nat.card_eq_fintype_card]
  change _ + _ = _ + B.b₂ at rank
  omega

end RelativeRows
end
end WeakSakuma.Terminal
end
end

/-! ## InducedChain -/
section

/-!
# Coboundary commutes with restriction to an induced nerve

Number the simplices on the two nerves independently. The resulting
index maps identify the entire set of sides of each included triangle,
so restriction preserves its coboundary sum.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {V X : Type} (U : V → Set X) (W : Set V)

section
variable {k i j : ℕ} (T : Fin i ≃ Overlap U k) (T' : Fin j ≃ Overlap (induced U W) k)

/-- Include a simplex using the chosen enumerations on both nerves. -/
def indexMap : Fin j ↪ Fin i :=
  (T'.toEmbedding.trans (includeFace U W)).trans T.symm.toEmbedding

theorem index_apply (t : Fin j) :
    T (indexMap U W T T' t) = includeFace U W (T' t) :=
  T.apply_symm_apply _

theorem index_range (t : Fin i) :
    t ∈ Set.range (indexMap U W T T') ↔ (↑(T t).val : Set V) ⊆ W := by
  rw [← include_range]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨T' u,(index_apply U W T T' u).symm⟩
  rintro ⟨s,h⟩
  exact ⟨T'.symm s,T.injective (by rw [index_apply,T'.apply_symm_apply,h])⟩

end

variable (S B : Skeleton) (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (E' : Fin B.e ≃ Overlap (induced U W) 2) (T' : Fin B.f ≃ Overlap (induced U W) 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (sides' : ∀ a t, a ∈ B.sidesOf t ↔ (E' a).val ⊆ (T' t).val)
include sides sides'

theorem index_sides (a : Fin B.e) (t : Fin B.f) :
    indexMap U W E E' a ∈ S.sidesOf (indexMap U W T T' t) ↔ a ∈ B.sidesOf t := by
  rw [sides,sides',index_apply,index_apply,include_subset]

theorem index_sides_eq (t : Fin B.f) :
    S.sidesOf (indexMap U W T T' t) = (B.sidesOf t).map (indexMap U W E E') := by
  ext a
  rw [Finset.mem_map]
  constructor
  · intro h
    obtain ⟨r,eq,sub⟩ := include_edge U W E T sides a (T' t) h
    refine ⟨E'.symm r,?_,E.injective ?_⟩
    · rwa [sides',E'.apply_symm_apply]
    rw [index_apply,E'.apply_symm_apply,eq]
  rintro ⟨i,hi,rfl⟩
  exact (index_sides U W S B E T E' T' sides sides' i t).mpr hi

theorem induced_chain (dis : S.Distinct) (dis' : B.Distinct) (x : Vec S.e) :
    S.d₁ x ∘ indexMap U W T T' = B.d₁ (x ∘ indexMap U W E E') := by
  funext t
  rw [Function.comp_apply,Skeleton.by_sides dis,Skeleton.by_sides dis',
    index_sides_eq U W S B E T E' T' sides sides',Finset.sum_map]
  rfl

end
end WeakSakuma.Terminal
end
end

/-! ## TetraParity -/
section

/-!
# Parity of the four triangular faces of a tetrahedron

A fixed edge of the tetrahedron occurs in exactly two triangular faces,
one for each vertex outside the edge. All other edges occur zero times.
The mod-two boundary of the collection of faces therefore vanishes.
-/

@[expose] public section
namespace WeakSakuma.Terminal
noncomputable section
variable {X V : Type} {U : V → Set X} {k : ℕ}

open scoped Classical in
/-- The indices of all triangles contained in the given tetrahedron. -/
def facets (T : Fin k ≃ Overlap U 3) (s : Overlap U 4) : Finset (Fin k) :=
  Finset.univ.filter fun t => (T t).val ⊆ s.val

@[simp] theorem mem_facets {T : Fin k ≃ Overlap U 3} {s : Overlap U 4} {t : Fin k} :
    t ∈ facets T s ↔ (T t).val ⊆ s.val := by
  classical
  simp [facets]

theorem tetra_edge_count (S : Skeleton)
    (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (s : Overlap U 4) (a : Fin S.e) :
    ((facets T s).filter fun t => a ∈ S.sidesOf t).card = 0 ∨
    ((facets T s).filter fun t => a ∈ S.sidesOf t).card = 2 := by
  classical
  by_cases h : (E a).val ⊆ s.val
  case neg =>
    left
    rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨inS,side⟩ := Finset.mem_filter.mp ht
    exact h (((sides a t).mp side).trans (mem_facets.mp inS))
  right
  let A := (E a).val
  let B := s.val \ A
  have two : A.card = 2 := (E a).property.1
  have size : B.card = 2 := by
    unfold B
    rw [Finset.card_sdiff_of_subset (show A ⊆ s.val from h),s.property.1,two]
  have sub (i : V) (hi : i ∈ B) : insert i A ⊆ s.val :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩
  have three (i : V) (hi : i ∈ B) : (insert i A).card = 3 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,two]
  obtain ⟨x,hx⟩ := s.property.2
  let face (i : V) (hi : i ∈ B) : Overlap U 3 :=
    ⟨insert i A,three i hi,x,fun j hj => hx j (sub i hi hj)⟩
  let index (i : V) (hi : i ∈ B) := T.symm (face i hi)
  have eq (i : V) (hi : i ∈ B) : (T (index i hi)).val = insert i A := by
    unfold index
    rw [T.apply_symm_apply]
  refine Eq.trans (Eq.symm ?_) size
  apply Finset.card_bij index
  · intro i hi
    rw [Finset.mem_filter,mem_facets,sides,eq i hi]
    exact ⟨sub i hi,Finset.subset_insert _ _⟩
  · intro i hi j hj same
    have inc : insert i A = insert j A := by rw [← eq i hi,same,eq j hj]
    have mem : i ∈ insert j A := inc ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp mem).resolve_right (Finset.mem_sdiff.mp hi).2
  intro t ht
  rw [Finset.mem_filter,mem_facets,sides] at ht
  have lt : A.card < (T t).val.card := by rw [two,(T t).property.1]; decide
  obtain ⟨i,hi,notin⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have bit : i ∈ B := Finset.mem_sdiff.mpr ⟨ht.1 hi,notin⟩
  refine ⟨i,bit,T.injective (Subtype.ext ?_)⟩
  rw [eq i bit]
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hi,ht.2⟩)
  rw [three i bit,(T t).property.1]

theorem tetra_parity (S : Skeleton)
    (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (dis : S.Distinct) (s : Overlap U 4) (x : Vec S.e) :
    ∑ i ∈ facets T s, S.d₁ x i = 0 := by
  have none : S.faceBoundary (facets T s) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a h
    have odd := (Finset.mem_filter.mp h).2
    rw [Nat.odd_iff] at odd
    rcases tetra_edge_count S E T sides s a with h|h <;> rw [h] at odd <;> contradiction
  rw [S.boundary_sum dis,none,Finset.sum_empty]

end
end WeakSakuma.Terminal
end
end

/-! ## BoundaryParity -/
section

/-!
# Even incidence on the boundary

Summing the mod-two identities for all tetrahedra cancels the internal
triangles in pairs. The remaining sum on the boundary vanishes on each
edge coordinate, so every boundary edge has even incidence.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

theorem boundary_column_sum (S B : Skeleton) (s : I → Finset (Fin S.f))
    (par : ∀ i (x : Vec S.e), ∑ t ∈ s i, S.d₁ x t = 0)
    (b : Fin B.f ↪ Fin S.f)
    (pair : ∀ t : Fin S.f, {i : I | t ∈ s i}.ncard = if t ∈ Set.range b then 1 else 2)
    (x : Vec S.e) : ∑ t, S.d₁ x (b t) = 0 := by
  have count (t : Fin S.f) :
      (Finset.univ.filter (fun i => t ∈ s i)).card = if t ∈ Set.range b then 1 else 2 := by
    rw [← pair,← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  have row (i : I) : (∑ t, if t ∈ s i then S.d₁ x t else 0) = 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,par]
  have col (t : Fin S.f) : (∑ i : I, if t ∈ s i then S.d₁ x t else 0) =
      if t ∈ Set.range b then S.d₁ x t else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,count]
    split
    · rw [one_smul]
    rw [two_smul,ZModModule.add_self]
  have total := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => row i)
  rw [Finset.sum_comm] at total
  simp_rw [col] at total
  have eq : Finset.univ.filter (fun t => t ∈ Set.range b) = Finset.univ.map b := by
    ext t
    simp [Set.mem_range]
  rw [← Finset.sum_filter,eq,Finset.sum_map] at total
  exact total

theorem boundary_even_incidence (S B : Skeleton) (s : I → Finset (Fin S.f))
    (par : ∀ i (x : Vec S.e), ∑ t ∈ s i, S.d₁ x t = 0)
    (b : Fin B.f ↪ Fin S.f) (e : Fin B.e ↪ Fin S.e)
    (pair : ∀ t : Fin S.f, {i : I | t ∈ s i}.ncard = if t ∈ Set.range b then 1 else 2)
    (chain : ∀ x : Vec S.e, S.d₁ x ∘ b = B.d₁ (x ∘ e)) (dis : B.Distinct) :
    ∀ i, Even (Finset.univ.filter (fun t => i ∈ B.sidesOf t)).card := by
  intro i
  have atom_eq : atom (e i) ∘ e = atom i := by
    funext j
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  have h := boundary_column_sum S B s par b pair (atom (e i))
  change ∑ t, (S.d₁ (atom (e i)) ∘ b) t = 0 at h
  rw [chain,atom_eq] at h
  simp only [Skeleton.side_bit dis,Finset.sum_boole] at h
  rw [Nat.even_iff,← ZMod.val_natCast,h,ZMod.val_zero]

end
end WeakSakuma.Terminal
end
end

/-! ## BoundaryCount -/
section

/-!
# Edge incidence count on a triangulated boundary

Every nonzero even degree is at least two. Each triangle contributes
one incidence at each of three distinct edges.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

theorem Skeleton.boundary_count (S : Skeleton) (dis : S.Distinct)
    (faces : ∀ i, ∃ t, i ∈ S.sidesOf t)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
    (upper : 3 * (S.f : ℤ) ≤ 2 * S.e) :
    2 * (S.e : ℤ) = 3 * S.f ∧
      ∀ i, (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card = 2 := by
  let d (i : Fin S.e) := ∑ t : Fin S.f, if i ∈ S.sidesOf t then (1:ℤ) else 0
  have deg (i : Fin S.e) (_ : i ∈ Finset.univ) : 2 ≤ d i := by
    obtain ⟨t,hi⟩ := faces i
    have pos : 0 < (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have parity := Nat.even_iff.mp (even i)
    rw [show d i = (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card from Finset.sum_boole _ _]
    omega
  have tri (t : Fin S.f) : (∑ i : Fin S.e, if i ∈ S.sidesOf t then (1:ℤ) else 0) = 3 := by
    obtain ⟨a,b,c⟩ := dis t
    have h : (S.sidesOf t).card = 3 :=
      Finset.card_eq_three.mpr ⟨_,_,_,a,b,c,rfl⟩
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,h]
    norm_num
  have total : ∑ i, d i = 3 * (S.f : ℤ) := by
    unfold d
    rw [Finset.sum_comm]
    simp_rw [tri]
    simp [mul_comm]
  have two : (∑ _i : Fin S.e, (2:ℤ)) = 2 * S.e := by simp [mul_comm]
  have eq := le_antisymm (Finset.sum_le_sum deg) (total.le.trans (upper.trans two.ge))
  refine ⟨two.symm.trans (eq.trans total),fun i => ?_⟩
  have step := (Finset.sum_eq_sum_iff_of_le deg).mp eq i (Finset.mem_univ _)
  unfold d at step
  rw [Finset.sum_boole] at step
  exact_mod_cast step.symm

end
end WeakSakuma.Terminal
end
end

/-! ## TetraConstant -/
section

/-!
# Propagating a relative cochain through the tetrahedra

Two different tetrahedra sharing a triangle exhaust the cofaces of
that triangle. It cannot belong to the boundary. Its elementary cochain
therefore has zero boundary restriction, and its incidence column is the
sum of the two tetrahedral basis vectors.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
open scoped Classical
noncomputable section

theorem tet_constant {V X : Type} [Fintype V] (U : V → Set X) (W : Set V) {k l : ℕ}
    (T : Fin k ≃ Overlap U 3) (b : Fin l ↪ Fin k)
    (bd : ∀ i, i ∈ Set.range b ↔ ↑(T i).val ⊆ W)
    (pair : ∀ t : Overlap U 3,
      {s : Overlap U 4 | t.val ⊆ s.val}.ncard = if ↑t.val ⊆ W then 1 else 2)
    (conn : ∀ w : Overlap U 4 → Bit, (∀ i j, (∃ t : Overlap U 3,
      t.val ⊆ i.val ∧ t.val ⊆ j.val) → w i = w j) → ∀ i j, w i = w j) :
    ∀ w : Overlap U 4 → Bit, (∀ i j, (∃ t : Fin k,
      (fun s => ∑ a ∈ facets T s, (atom t : Vec k) a) = atom i + atom j ∧
      (atom t : Vec k) ∘ b = 0) → w i = w j) → ∀ i j, w i = w j := by
  intro w step
  apply conn w
  rintro i j ⟨t,hi,hj⟩
  by_cases ne : i = j
  · rw [ne]
  obtain ⟨a,rfl⟩ := T.surjective t
  let A := {s : Overlap U 4 | (T a).val ⊆ s.val}
  have incl : ({i,j} : Set (Overlap U 4)) ⊆ A := by
    rintro s (rfl|h)
    · exact hi
    rw [mem_singleton_iff.mp h]
    exact hj
  have size : A.ncard = if ↑(T a).val ⊆ W then 1 else 2 := pair _
  have inside : ¬ ↑(T a).val ⊆ W := by
    intro sub
    have le := Set.ncard_le_ncard incl
    rw [Set.ncard_pair ne,size,if_pos sub] at le
    exact (by decide : ¬ (2 : ℕ) ≤ 1) le
  rw [if_neg inside] at size
  have eq := Set.eq_of_subset_of_ncard_le incl (size.trans (Set.ncard_pair ne).symm).le
  apply step i j
  refine ⟨a,?_,?_⟩
  · funext s
    have mem : a ∈ facets T s ↔ s = i ∨ s = j := by
      rw [mem_facets]
      change s ∈ A ↔ _
      rw [← eq,mem_insert_iff,mem_singleton_iff]
    have val : (∑ u ∈ facets T s, (atom a : Vec k) u) =
        if a ∈ facets T s then 1 else 0 := by
      simp [atom,Pi.basisFun_apply,Pi.single_apply]
    rw [val]
    by_cases h : s = i
    · subst s
      simp [atom,Pi.basisFun_apply,mem,ne]
    by_cases g : s = j
    · subst s
      simp [atom,Pi.basisFun_apply,mem,Ne.symm ne]
    simp [atom,Pi.basisFun_apply,mem,h,g]
  funext d
  have n : b d ≠ a := fun h => inside ((bd a).mp ⟨d,h⟩)
  simp [atom,Pi.basisFun_apply,n]

end
end WeakSakuma.Terminal
end
end

/-! ## TerminalEuler -/
section

/-!
# Euler comparison without triangulating the double

Exactness of punctured stars gives a local Euler inequality. Summing it
and counting pairs of incident faces gives the needed global inequality.
The opposite inequality follows from the two cycle spaces. Equality forces
exactness on the entire boundary, including when it is disconnected.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Terminal Module
open scoped Classical
noncomputable section

namespace Terminal

namespace Numbered
variable {V X : Type} [Fintype V] {U : V → Set X} {W : Set V}
  (S : Numbered U) (B : Numbered (induced U W))

omit [Fintype V] in
theorem nv : Nat.card V = S.sk.v := (Nat.card_congr S.v.symm).trans (Nat.card_fin _)
omit [Fintype V] in
theorem ne : Nat.card (Overlap U 2) = S.sk.e := (Nat.card_congr S.E.symm).trans (Nat.card_fin _)
omit [Fintype V] in
theorem nf : Nat.card (Overlap U 3) = S.sk.f := (Nat.card_congr S.T.symm).trans (Nat.card_fin _)

abbrev edges := indexMap U W S.E B.E
abbrev faces := indexMap U W S.T B.T

omit [Fintype V] in
theorem restrict_chain (x : Vec S.sk.e) :
    S.sk.d₁ x ∘ S.faces B = B.sk.d₁ (x ∘ S.edges B) :=
  induced_chain U W S.sk B.sk S.E S.T B.E B.T S.sides B.sides S.dis B.dis x

variable (pair : ∀ t : Overlap U 3,
  {s : Overlap U 4 | t.val ⊆ s.val}.ncard = if (↑t.val : Set V) ⊆ W then 1 else 2)
include pair

include S in
theorem even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ B.sk.sidesOf t)).card := by
  have p (t : Fin S.sk.f) : {s : Overlap U 4 | t ∈ facets S.T s}.ncard =
      if t ∈ range (S.faces B) then 1 else 2 := by
    simp only [mem_facets,faces,index_range]
    exact pair _
  exact boundary_even_incidence S.sk B.sk (facets S.T) (tetra_parity S.sk S.E S.T S.sides S.dis)
    (S.faces B) (S.edges B) p (S.restrict_chain B) B.dis

theorem link_bound (ex : ∀ v, CoversExact (linkFamily U v))
    (tet : ∀ v, ∃ s : Overlap U 4, v ∈ s.val) :
    2 * (S.sk.chi - Nat.card (Overlap U 4)) ≤ (B.sk.v : ℤ) - B.sk.f + B.sk.f / 2 := by
  have p (v : V) (h : v ∉ W) (t : Overlap U 3) (hv : v ∈ t.val) :
      {s : Overlap U 4 | t.val ⊆ s.val}.ncard = 2 := by
    rw [pair,if_neg (fun a => h (a hv))]
  have count := link_euler U W ex tet p
  have faces' := face_count U W pair
  change 4 * (Nat.card (Overlap U 4) : ℤ) + Nat.card (Overlap (induced U W) 3) =
      2 * Nat.card (Overlap U 3) at faces'
  rw [S.nv,← Nat.card_coe_set_eq,B.nv,S.ne,S.nf] at count
  rw [B.nf,S.nf] at faces'
  unfold Skeleton.chi
  omega

variable (conn : ∀ w : Overlap U 4 → Bit, (∀ i j, (∃ t : Overlap U 3,
    t.val ⊆ i.val ∧ t.val ⊆ j.val) → w i = w j) → ∀ i j, w i = w j)
include conn

theorem relative_lower [Nonempty (Overlap U 4)] (ex : S.sk.AllExact) (pop : Nonempty (Fin S.sk.v)) :
    (B.sk.b₂ : ℤ) ≤ S.sk.chi - Nat.card (Overlap U 4) := by
  letI := Fintype.ofFinite (Overlap U 4)
  let A : RelativeRows S.sk B.sk (Overlap U 4) := {
    rows := LinearMap.pi fun s => ∑ i ∈ facets S.T s, readBit i
    bd := LinearMap.pi fun t => readBit (S.faces B t)
    onto := by
      intro y
      refine ⟨Function.extend (S.faces B) y 0,?_⟩
      exact funext fun t => (S.faces B).injective.extend_apply y 0 t
    cycles := by
      intro x
      funext s
      simp only [LinearMap.pi_apply,LinearMap.sum_apply]
      exact tetra_parity S.sk S.E S.T S.sides S.dis s x
    chain := fun x => ⟨_,S.restrict_chain B x⟩
    constant := by
      intro w step
      apply tet_constant U W S.T (S.faces B) (index_range U W S.T B.T) pair conn w
      intro i j same
      apply step
      obtain ⟨t,h,e⟩ := same
      refine ⟨t,?_,e⟩
      funext s
      simp only [LinearMap.pi_apply,LinearMap.sum_apply]
      exact congrFun h s }
  exact A.lower ex pop

theorem sharp [Nonempty (Overlap U 4)] (ex : S.sk.AllExact) (pop : Nonempty (Fin S.sk.v))
    (localEx : ∀ v, CoversExact (linkFamily U v)) (tet : ∀ v, ∃ s : Overlap U 4, v ∈ s.val)
    (cover : ∀ w, ∃ a, w = B.sk.left a ∨ w = B.sk.right a)
    (faces' : ∀ i, ∃ t, i ∈ B.sk.sidesOf t) :
    B.sk.AllExact ∧ ∀ i, (Finset.univ.filter (fun t => i ∈ B.sk.sidesOf t)).card = 2 := by
  have par := S.even B pair
  have l := S.link_bound B pair localEx tet
  have r := S.relative_lower B pair conn ex pop
  have v := B.sk.boundary_vertex_rank B.tri B.dis cover faces' par
  have eq := B.sk.chi_defect
  have sub := Submodule.finrank_mono (B.sk.complex B.tri)
  unfold Skeleton.chi at eq
  obtain ⟨count,two⟩ := B.sk.boundary_count B.dis faces' par (by omega)
  exact ⟨B.sk.allExact_iff.mpr (Submodule.eq_of_le_of_finrank_eq
    (B.sk.complex B.tri) (by omega)).ge,two⟩

end Numbered
end Terminal
end
end WeakSakuma
end
end

/-! ## FlatThin -/
section

/-!
# The nerve of a marked disk

Contractibility rules out connected double covers. For an edge, the third
vertices of its incident triangles are distinguished by the two signs of
the coherent orientation on the triangulated disk.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Tower Terminal Position
open scoped Classical
noncomputable section

variable {γ : T → StandardDisk} (D : FlatLoop γ)

theorem star_exact : CoversExact D.star := by
  letI := disk_contractible
  apply D.K.star_cover D.e
  intro p _
  let A : Stage StandardDisk := ⟨StandardDisk,id,continuous_id⟩
  obtain ⟨g,cg,lift⟩ := contractible_lift p.cov p.onto A.f A.cf
  exact p.multi (injective_of_section p.cov cg lift)

theorem star_thin (S : Skeleton) (E : Fin S.e ≃ Overlap D.star 2)
    (T' : Fin S.f ≃ Overlap D.star 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T' t).val) :
    S.thin Finset.univ := by
  obtain ⟨u,inj⟩ := disk_orientation D.e.symm
  intro a
  obtain ⟨i,j,ij,edge⟩ := Finset.card_eq_two.mp (E a).property.1
  let C := Finset.univ.filter fun t => a ∈ S.sidesOf t
  have third (t : Fin S.f) (ht : t ∈ C) :
      ∃ k, i ≠ k ∧ j ≠ k ∧ present D.K {i,j,k} ∧ (T' t).val = {i,j,k} := by
    obtain ⟨k,off,h⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨(sides a t).mp (Finset.mem_filter.mp ht).2,by rw [(E a).property.1,(T' t).property.1]⟩
    rw [edge] at off h
    have out : k ≠ i ∧ k ≠ j := by simpa using off
    have eq : (T' t).val = {i,j,k} := by
      rw [← h,Finset.insert_comm,Finset.pair_comm k j]
    obtain ⟨z,hz⟩ := (T' t).property.2
    rw [eq] at hz
    exact ⟨k,out.1.symm,out.2.symm,⟨_,(D.e.symm z).property,
      fun l hl => (D.in_star_iff z l).mp (hz l hl)⟩,eq⟩
  have : Nonempty D.V := ⟨i⟩
  choose! k left right has eq using third
  change C.card ≤ 2
  rw [← Set.ncard_coe_finset]
  let sign (t : Fin S.f) := decide (0 < u.mag i j (k t))
  have mono : InjOn sign (↑C : Set (Fin S.f)) := by
    intro t ht r hr same
    suffices k t = k r from T'.injective (Subtype.ext (by rw [eq t ht,eq r hr,this]))
    by_contra h
    have neg := inj.adj ij (left t ht) (right t ht) (left r hr) (right r hr)
      h (has t ht) (has r hr)
    rcases mul_neg_iff.mp neg with ⟨plus,minus⟩|⟨minus,plus⟩ <;>
      simp [sign,plus,minus.not_gt] at same
  rw [← mono.ncard_image]
  simpa using ncard_le_ncard (subset_univ (sign '' (↑C : Set (Fin S.f))))

theorem thin (N : Numbered D.star) : N.sk.thin Finset.univ :=
  D.star_thin N.sk N.E N.T N.sides

theorem exactness (N : Numbered D.star) : N.sk.AllExact :=
  N.nerve.exact_of_equiv N.v D.star_exact

end
end WeakSakuma.FlatLoop
end
end

/-! ## CollarTests -/
section

/-!
# Separating compact sets by finitely many pairs of affine tests

For each pair of distinct points, a coordinate separates them. Place
two parallel tests strictly between their coordinates, with disjoint
closed positive half-spaces. The strict inequalities persist on product
neighborhoods, and compactness gives a finite set of test pairs.
-/

@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

variable {V : Type} [Fintype V]

private theorem opposite_tests {x y : V → ℝ} (ne : x ≠ y) :
    ∃ a b : AffineTest (V → ℝ), 0 < a.eval x ∧ 0 < b.eval y ∧
      ∀ z, 0 ≤ a.eval z → 0 ≤ b.eval z → False := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have sep : ∃ L : (V → ℝ) →ₗ[ℝ] ℝ, L y < L x := by
    rcases lt_or_gt_of_ne h with lo|hi
    · exact ⟨-(LinearMap.proj i),neg_lt_neg lo⟩
    exact ⟨LinearMap.proj i,hi⟩
  obtain ⟨L,lt⟩ := sep
  obtain ⟨c,lc,hc⟩ := exists_between lt
  obtain ⟨d,cd,hd⟩ := exists_between hc
  refine ⟨⟨L,d⟩,⟨-L,-c⟩,sub_pos.mpr hd,sub_pos.mpr (neg_lt_neg lc),?_⟩
  intro z hz hw
  have low : d ≤ L z := sub_nonneg.mp hz
  have high : -c ≤ -L z := sub_nonneg.mp hw
  exact cd.not_ge (low.trans (neg_le_neg_iff.mp high))

theorem collar_tests {M N : Set (V → ℝ)}
    (cm : IsCompact M) (cn : IsCompact N) (dis : Disjoint M N) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest (V → ℝ)),
      ∀ x ∈ M, ∀ y ∈ N, ∀ z : V → ℝ,
        (∀ j, 0 ≤ (p j).eval x → 0 ≤ (p j).eval z) →
        (∀ j, 0 ≤ (p j).eval y → 0 ≤ (p j).eval z) → False := by
  classical
  let I := {p : AffineTest (V → ℝ) × AffineTest (V → ℝ) //
    ∀ z, 0 ≤ p.1.eval z → 0 ≤ p.2.eval z → False}
  let U := fun i : I => {x | 0 < i.val.1.eval x} ×ˢ {y | 0 < i.val.2.eval y}
  have op (i) : IsOpen (U i) :=
    (isOpen_lt continuous_const i.val.1.eval_cont).prod
      (isOpen_lt continuous_const i.val.2.eval_cont)
  have cover : M ×ˢ N ⊆ ⋃ i, U i := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨a,b,ha,hb,h⟩ := opposite_tests (show x ≠ y from
      fun eq => Set.disjoint_left.mp dis hx (eq.symm ▸ hy))
    exact mem_iUnion.mpr ⟨⟨(a,b),h⟩,ha,hb⟩
  obtain ⟨s,small⟩ := (cm.prod cn).elim_finite_subcover U op cover
  let p : (↥s ⊕ ↥s) → AffineTest (V → ℝ) :=
    Sum.elim (fun i => i.val.val.1) (fun i => i.val.val.2)
  refine ⟨_,inferInstance,p,?_⟩
  intro x hx y hy z left right
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (small (show (x,y) ∈ M ×ˢ N from ⟨hx,hy⟩))
  have a : 0 < i.val.1.eval x := h.1
  have b : 0 < i.val.2.eval y := h.2
  exact i.property z (left (.inl ⟨i,hi⟩) a.le) (right (.inr ⟨i,hi⟩) b.le)

end
end WeakSakuma
end
end

/-! ## MeshSigns -/
section

/-!
# Affine signs in a finite triangulation

Each vertex in the support of a point satisfies every weak sign
condition that holds at the point.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set
noncomputable section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {J : Type} [Fintype J] (A : FiniteCells X J)

theorem vertex_label (x : ↥A.K.points) (i : A.V) (hi : x.val i ≠ 0) :
    A.label (A.realize x) ⊆ A.label (A.center i) := by
  obtain ⟨j,_,eq,small⟩ := A.point_label (u := x.val) x.property
  change A.label (A.point x.val) ⊆ _
  rw [eq,A.center_label]
  exact small i hi

theorem vertex_sign (x : ↥A.K.points) (i : A.V) (hi : x.val i ≠ 0)
    (p : AffineTest X) (hp : p ∈ Set.range A.test) (hx : 0 ≤ p.eval (A.realize x)) :
    0 ≤ p.eval (A.center i) := by
  obtain ⟨j,rfl⟩ := hp
  exact (A.sub_iff.mp (A.vertex_label x i hi)).1 j hx

end
end WeakSakuma.FiniteCells
end
end

/-! ## AffineTriangle -/
section

/-!
# Barycentric formulas on a refinement

A linear map commutes with the realization of the sign-face complex.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
noncomputable section
variable {J : Type} [Fintype J]

theorem map_realize {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (A : FiniteCells X J) (L : X →ₗ[ℝ] R3) (x : ↥A.K.points) :
    L (A.realize x) = Position.affine (L ∘ A.center) x := by
  simp only [realize,Function.comp_apply,point,map_sum,map_smul,Position.affine]

theorem linear_refine {V : Type} [Fintype V] (A : FiniteCells (V → ℝ) J)
    (v : V → R3) (x : ↥A.K.points) :
    ∑ i, A.realize x i • v i =
      Position.affine (fun j => ∑ i, A.center j i • v i) x := by
  let L : (V → ℝ) →ₗ[ℝ] R3 := ∑ i, (LinearMap.proj i).smulRight (v i)
  simpa only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Function.comp_def] using A.map_realize L x

end
end WeakSakuma.FiniteCells
end
end

/-! ## RefineCollar -/
section

/-!
# Refinement away from a protected collar

In coordinates on the original source complex, the closed inner disk
and a closed outer collar are disjoint compact sets. Finitely many
affine tests separate them even after weak inequalities are taken at
both ends. In the resulting subdivision, no vertex is used by points
of both sets. The map on the disk is unchanged.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Tower Function Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D : Upstairs p a U}

omit [T2Space X] in
theorem TriangleMap.refine (M : TriangleMap (q ∘ D.shadow)) {b c : ℝ} (bc : b < c)
    (small : c < 1)
    (clear : ∀ z w : StandardDisk, b ≤ ‖z.val‖ → D.shadow z = D.shadow w → z = w) :
    Nonempty (Mesh q D) := by
  let f := fun z => (M.coord z).val
  have cf : Continuous f := M.coord.continuous.subtype_val
  let L := {z : StandardDisk | ‖z.val‖ ≤ b}
  let R := {z : StandardDisk | c ≤ ‖z.val‖}
  have cl : IsCompact L := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have cr : IsCompact R := (isClosed_le continuous_const continuous_subtype_val.norm).isCompact
  have dis : Disjoint (f '' L) (f '' R) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
    have e : w = z := M.coord.injective (Subtype.ext eq)
    subst w
    exact bc.not_ge (le_trans hw hz)
  obtain ⟨I,inst,tests,sep⟩ := collar_tests (cl.image cf) (cr.image cf) dis
  have hulls := M.K.hulls M.dim
  obtain ⟨J,fin,A,reg,extra⟩ := hull_cells M.K.compact hulls tests
  let e : ↥A.K.points ≃ₜ ↥M.K.points := A.realize_embedding.toHomeomorph.trans
    (Homeomorph.setCongr (A.realize_range.trans reg))
  let g := M.coord.trans e.symm
  have eq (z) : A.realize (g z) = f z := congrArg Subtype.val (e.apply_symm_apply (M.coord z))
  let W := {i : A.V | ∃ z ∈ L, (g z).val i ≠ 0}
  refine ⟨⟨A.V,A.K,A.flat_dim (k := 2) (reg.symm ▸ hulls.flat_cover),g,
    fun j => ∑ i, (A.center j) i • M.v i,?_,W,b,c,bc,small,clear,?_,?_⟩⟩
  · intro z
    have lin := A.linear_refine M.v (g z)
    rw [eq] at lin
    exact (M.linear z).trans lin
  · rintro z hz i ⟨w,hw,hi⟩
    by_contra hn
    apply sep _ (mem_image_of_mem f hw) _ (mem_image_of_mem f (show z ∈ R from hz.le))
      (A.center i)
    · intro j hj
      exact A.vertex_sign (g w) i hi _ (extra j) (by rwa [eq])
    · intro j hj
      exact A.vertex_sign (g z) i hn _ (extra j) (by rwa [eq])
  · exact fun z hz i hi => ⟨z,hz.le,hi⟩

omit [T2Space X] in
theorem TriangleMap.mesh (M : TriangleMap (q ∘ D.shadow)) (two : p.Two)
    (ia : Injective a) (out : ∀ s, a s ∉ U) : Nonempty (Mesh q D) := by
  obtain ⟨r,_,lt,clear⟩ := protected_projection two D.emb.isEmbedding ia out D.edge D.inside
  obtain ⟨b,rb,b1⟩ := exists_between lt
  obtain ⟨c,bc,c1⟩ := exists_between b1
  exact M.refine bc c1 (fun z w h => clear z w (rb.trans_le h))

end
end WeakSakuma.Position
end
end

/-! ## LooseDisk -/
section

/-!
# An embedded PL square with a specified boundary set

The parametrization of the boundary may be chosen freely, including
its orientation. Only the image under the projection is tested for
piecewise affinity.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {a : T → X} {U : Set X} {q : X → R3}

def LooseDisk (q : X → R3) (A U : Set X) : Prop :=
  ∃ d : Plane → X, ContinuousOn d slab ∧ InjOn d slab ∧ Tame.Poly.Form slab (q ∘ d) ∧
    range (d ∘ rim) = A ∧ (∀ x, ‖x‖ < 1 → d x ∈ U)

theorem match_square_rim {d : Plane → X} (cd : ContinuousOn d slab) (id' : InjOn d slab)
    (ha : IsEmbedding a) (same : range (d ∘ rim) = range a) :
    ∃ k : Plane → Plane, ContinuousOn k (range rim) ∧ InjOn k (range rim) ∧
      MapsTo k (range rim) (range rim) ∧ ∀ s, d (k (rim s)) = a s := by
  have ha' : IsEmbedding (d ∘ rim) :=
    ((cd.comp_continuous rim_cont (fun s => (rim_norm s).le)).isClosedEmbedding
      (fun s t h => rim_inj (id' (rim_norm s).le (rim_norm t).le h))).isEmbedding
  obtain ⟨e,h⟩ := trace_matching ha ha' same.symm
  have em := (rim_cont.isClosedEmbedding rim_inj).isEmbedding
  let r := em.toHomeomorph
  let k (x : Plane) := if hx : x ∈ range rim then rim (e (r.symm ⟨x,hx⟩)) else 0
  have eq (s) : k (rim s) = rim (e s) := by
    rw [show k (rim s) = rim (e (r.symm (r s))) from by simp only [k,dif_pos (mem_range_self s)]; rfl,r.symm_apply_apply]
  refine ⟨k,continuousOn_iff_continuous_restrict.mpr ?_,?_,?_,fun s => by rw [eq]; exact h s⟩
  · apply (rim_cont.comp (e.continuous.comp r.symm.continuous)).congr
    intro x
    change rim (e (r.symm x)) = k x.val
    simp only [k,dif_pos x.property]
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ p
    simp only [eq] at p
    exact congrArg rim (e.injective (rim_inj p))
  · rintro _ ⟨s,rfl⟩
    rw [eq]
    exact mem_range_self _

end
end WeakSakuma
end
end

/-! ## RimSlope -/
section

/-!
# Affine formulas for a prescribed slope on the square rim

Read the parameter on the rim itself. The four formulas agree modulo
one at corners, so every winding is compatible with this choice.
-/

@[expose] public section
namespace WeakSakuma
open Set Radial Tame.Poly

theorem rim_slope {F : Domain → R3} (pl : Tame.Subdivision.WrapPL F) (m : ℤ) :
    ∃ g : Plane → R3, Form (range rim) g ∧ ∀ s, g (rim s) = slope F m s := by
  have t := squareRead_form (range rim)
  refine ⟨fun z => slope F m (modOne (squareRead z)),?_,?_⟩
  · simpa only [Tame.Subdivision.angles,modOne_zmul,slope]
      using pl.angle t (t.mul (m:ℝ)) (isCompact_range rim_cont)
  intro s
  exact congrArg (slope F m) (rim_inj (squareRead_rim (rim_norm _)))

end WeakSakuma
end
end

/-! ## ConeAffine -/
section

/-!
# Extending finite affine formulas over a square

A coned affine map keeps its linear part. Its constant term is
multiplied by the square norm, which has finitely many affine pieces.
-/
@[expose] public section
namespace WeakSakuma
open Set Radial Tame.Poly
noncomputable section

theorem cone_affine {f F : Plane → Plane} (form : Form (range rim) f)
    (zero : F 0 = 0) (rad : ∀ x, 0 < ‖x‖ → F x = ‖x‖ • f (‖x‖⁻¹ • x)) :
    Form slab F := by
  obtain ⟨A,fin,sel⟩ := form
  let := fin.fintype
  refine Writes.select (fun a : A => fun x => a.val.linear x + ‖x‖ • a.val 0)
    (fun a => (Writes.affine slab id a.val.linear.toAffineMap).add
      ((Writes.ident slab id).norm2.act _)) ?_
  intro x _
  by_cases h : x = 0
  · obtain ⟨a,m,_⟩ := sel _ (mem_range_self (0:T))
    exact ⟨⟨a,m⟩,by simp [h,zero]⟩
  have hx := norm_pos_iff.mpr h
  obtain ⟨a,m,e⟩ := sel _ ⟨angle x hx,rim_angle x hx⟩
  refine ⟨⟨a,m⟩,?_⟩
  change F x = a.linear x + ‖x‖ • a 0
  rw [rad x hx,e,id_eq,congrFun a.decomp,Pi.add_apply,smul_add]
  simp only [map_smul,smul_inv_smul₀ hx.ne']

end
end WeakSakuma
end
end

/-! ## ConeRim -/
section

/-!
# Extending a rim map along square rays

Normalize each nonzero direction to the square rim and send its radius
to the same radius on the image ray. The norm identity proves continuity
at the origin and recovers the radial coordinate in the injectivity proof.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Radial
noncomputable section

theorem extend_rim_map {k : Plane → Plane} (cont : ContinuousOn k (range rim))
    (inj : InjOn k (range rim)) (sub : MapsTo k (range rim) (range rim)) :
    ∃ K : Plane → Plane, Continuous K ∧ Injective K ∧ (∀ x, ‖K x‖ = ‖x‖) ∧
      EqOn K k (range rim) ∧ (∀ x, 0 < ‖x‖ → K x = ‖x‖ • k (‖x‖⁻¹ • x)) := by
  let d : Plane → Plane := fun x => ‖x‖⁻¹ • x
  let K : Plane → Plane := fun x => ‖x‖ • k (d x)
  have zero : K 0 = 0 := by simp [K]
  have mem (x : Plane) (h : 0 < ‖x‖) : d x ∈ range rim :=
    ⟨angle x h,rim_angle x h⟩
  have nr (x : Plane) : ‖K x‖ = ‖x‖ := by
    by_cases e : x = 0
    · rw [e,zero]
    obtain ⟨s,hs⟩ := sub (mem x (norm_pos_iff.mpr e))
    rw [show K x = ‖x‖ • k (d x) from rfl,norm_smul_of_nonneg (norm_nonneg x),← hs,
      rim_norm,mul_one]
  refine ⟨K,continuous_iff_continuousAt.mpr ?_,?_,nr,?_,fun _ _ => rfl⟩
  · intro x
    by_cases e : x = 0
    · subst x
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      refine ⟨ε,hε,fun y hy => ?_⟩
      rwa [zero,dist_zero_right,nr,← dist_zero_right]
    have pos := norm_pos_iff.mpr e
    have cd : ContinuousAt d x :=
      (continuousAt_id.norm.inv₀ pos.ne').smul continuousAt_id
    have lim : Tendsto d (𝓝 x) (𝓝[range rim] (d x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cd,(continuousAt_id.norm.eventually
        (lt_mem_nhds pos)).mono fun y hy => mem y hy⟩
    have ck : ContinuousAt (k ∘ d) x := (cont _ (mem x pos)).tendsto.comp lim
    exact continuousAt_id.norm.smul ck
  · intro x y h
    have eq : ‖x‖ = ‖y‖ := (nr x).symm.trans ((congrArg norm h).trans (nr y))
    by_cases e : x = 0
    · rw [e,norm_zero] at eq
      exact e.trans (norm_eq_zero.mp eq.symm).symm
    have pos := norm_pos_iff.mpr e
    have pos' : 0 < ‖y‖ := eq ▸ pos
    have same : k (d x) = k (d y) := by
      have a := congrArg (fun z => ‖x‖⁻¹ • z) h
      simpa only [K,← eq,inv_smul_smul₀ pos.ne'] using a
    have dir := inj (mem x pos) (mem y pos') same
    have back := congrArg (fun z => ‖x‖ • z) dir
    simpa only [d,← eq,smul_inv_smul₀ pos.ne'] using back
  · rintro _ ⟨s,rfl⟩
    simp [K,d]

end
end WeakSakuma
end
end

/-! ## Intrexagon.PolyInverse -/
section

/-! # Affine formulas for inverse coordinates at all points, including edges -/
@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {U : Set X} {f : X → Y} {x : X} {A : Set (X →ᵃ[ℝ] Y)}

theorem left_of_affine (a : X →ᵃ[ℝ] Y) (inj : Injective a) :
    ∃ b : Y →ᵃ[ℝ] X, LeftInverse b a := by
  obtain ⟨l,e⟩ := a.linear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (a.linear_injective_iff.mpr inj))
  refine ⟨l.toAffineMap.comp (AffineMap.id ℝ _ - AffineMap.const ℝ _ (a 0)),fun x => ?_⟩
  change l (a x - a 0) = x
  have s : a x = a.linear x + a 0 := congrFun a.decomp _
  rw [s,add_sub_cancel_right]
  exact DFunLike.congr_fun e x

theorem invertible_at [FiniteDimensional ℝ X] (c : ContinuousOn f U) (i : InjOn f U)
    (d : U ⊆ closure (interior U)) (fin : A.Finite) (w : ∀ x ∈ U, ∃ a ∈ A, f x = a x)
    (x) (m : x ∈ U) : ∃ a ∈ A, Injective a ∧ f x = a x := by
  obtain ⟨O,b,o,t⟩ := _root_.mem_nhds_iff.mp (active c m fin)
  have e := mem_closure_iff.mp (d m) O o t
  obtain ⟨a,l,V,j,g,⟨y,h⟩,v⟩ := branch_of_finite
    (c.mono (inter_subset_right.trans interior_subset)) (o.inter isOpen_interior)
      e fin (fun z u => w z (interior_subset u.2))
  have s : V ⊆ U := j.trans (inter_subset_right.trans interior_subset)
  refine ⟨a,l,affine_inj ?_ (g.mem_nhds h),b (j h).1 a l (s h) (v h)⟩
  intro u r z q eq
  exact i (s r) (s q) ((v r).trans (eq.trans (v q).symm))

theorem inverse [FiniteDimensional ℝ X] (p : Form U f) (c : ContinuousOn f U)
    (i : InjOn f U) (d : U ⊆ closure (interior U)) : Writes U f id := by
  obtain ⟨S,a,t⟩ := p
  let B := {b ∈ S | Injective b}
  have b : B.Finite := a.sep _
  choose g h using fun v : B => left_of_affine v.val v.property.2
  have := b.fintype
  refine ⟨range g,finite_range g,?_⟩
  intro x m
  obtain ⟨k,u,w,z⟩ := invertible_at c i d a t x m
  let v : B := ⟨k,u,w⟩
  exact ⟨_,mem_range_self v,by rw [z]; exact (h v x).symm⟩

theorem inverse_convex [FiniteDimensional ℝ X] (p : Form U f) (c : ContinuousOn f U)
    (i : InjOn f U) (d : Convex ℝ U) (m : (interior U).Nonempty) :
    Writes U f id :=
  inverse p c i (by rw [d.closure_interior_eq_closure_of_nonempty_interior m]; exact subset_closure)

theorem inverse_map {ι : Type*} {S : Set ι} {x : ι → X} {y : ι → Y}
    (w : Writes S y x) {k : Y → X} (e : ∀ i ∈ S, k (y i) = x i) :
    Form (y '' S) k := by
  obtain ⟨B,b,t⟩ := w
  refine ⟨B,b,?_⟩
  rintro _ ⟨i,m,rfl⟩
  rw [e i m]
  exact t i m

end
end Tame.Poly
end
end

/-! ## InverseRim -/
section

/-!
# Finite affine formulas for the inverse on the square rim

Unwrap the rim on the unit interval. Each affine formula on that
interval has a left inverse or is constant. For a constant formula
any one of its parameters recovers the same rim point by injectivity.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Tame.Poly
noncomputable section

theorem rim_inverse_form_on {S : Set Plane} {d g : Plane → R3} {k : Plane → Plane}
    (form : Form slab d) (inj : InjOn d (range rim)) (gf : Form S g)
    (sub : MapsTo k S (range rim)) (eq : ∀ x ∈ S, d (k x) = g x) : Form S k := by
  let r := rim ∘ modOne
  let I := Icc (0:ℝ) 1
  obtain ⟨A,fin,w⟩ := form.comp rim_unit (fun _ _ => (rim_norm _).le)
  have pick (a : A) : ∃ b : R3 →ᵃ[ℝ] ℝ, ∀ t ∈ I, d (r t) = a.val t →
      b (d (r t)) ∈ I ∧ r (b (d (r t))) = r t := by
    by_cases j : Injective a.val
    · obtain ⟨b,l⟩ := left_of_affine a.val j
      exact ⟨b,fun t m e => by rw [e,l]; exact ⟨m,rfl⟩⟩
    obtain ⟨x,y,e,n⟩ := not_injective_iff.mp j
    have ac : a.val = AffineMap.const ℝ ℝ (a.val y) := affine_line_ext e rfl n
    by_cases h : ∃ u ∈ I, d (r u) = a.val u
    · obtain ⟨u,m,l⟩ := h
      refine ⟨AffineMap.const ℝ R3 u,fun t _ q => ⟨m,?_⟩⟩
      apply inj (mem_range_self _) (mem_range_self _)
      change d (r u) = d (r t)
      rw [l,q,ac]
      rfl
    exact ⟨0,fun t m q => (h ⟨t,m,q⟩).elim⟩
  choose b hb using pick
  let := fin.fintype
  have rev : Writes I (d ∘ r) r := by
    obtain ⟨B,f,u⟩ := rim_unit
    refine ⟨image2 (fun a p => p.comp (b a)) univ B,finite_univ.image2 _ f,?_⟩
    intro t m
    obtain ⟨a,i,j⟩ := w t m
    obtain ⟨l,e⟩ := hb ⟨a,i⟩ t m j
    obtain ⟨p,k,o⟩ := u _ l
    exact ⟨_,mem_image2.mpr ⟨⟨a,i⟩,mem_univ _,p,k,rfl⟩,e.symm.trans o⟩
  let t := squareRead ∘ k
  have e (x) (h : x ∈ S) : t x ∈ I ∧ r (t x) = k x := by
    have n : ‖k x‖ = 1 := by obtain ⟨s,m⟩ := sub h; rw [← m,rim_norm]
    exact ⟨(squareRead_right n).1,squareRead_rim n⟩
  have v := rev.reparam (show MapsTo t S I from fun x h => (e x h).1)
  exact gf.trans ((v.move fun x h => (congrArg d (e x h).2).trans (eq x h)).congr
    fun x h => (e x h).2)

end
end WeakSakuma
end
end

/-! ## SetBoundary -/
section

/-!
# Restoring the prescribed boundary

The projection of the required boundary is injective and has a finite
family of affine formulas. These two facts suffice to recover the change
of parameter from an arbitrary PL square with the same boundary set.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {a : T → X} {U : Set X} {q : X → R3}

theorem LooseDisk.prescribe (D : LooseDisk q (range a) U) (ha : IsEmbedding a)
    (inj : Injective (q ∘ a)) {g : Plane → R3}
    (gf : Tame.Poly.Form (range rim) g) (edge : ∀ s, g (rim s) = q (a s)) :
    ∃ d : Plane → X, ContinuousOn d slab ∧ InjOn d slab ∧ Tame.Poly.Form slab (q ∘ d) ∧
      (∀ s, d (rim s) = a s) ∧ (∀ x, ‖x‖ < 1 → d x ∈ U) := by
  obtain ⟨d,cd,id',form,same,inside⟩ := D
  obtain ⟨k,ck,ik,mk,h⟩ := match_square_rim cd id' ha same
  have iq : InjOn q (range a) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    exact congrArg a (inj e)
  have iq' : InjOn (q ∘ d) (range rim) := by
    have maps : MapsTo d (range rim) (range a) := by
      rintro _ ⟨s,rfl⟩
      rw [← same]
      exact mem_range_self (f := d ∘ rim) s
    exact iq.comp (id'.mono rim_subset_slab) maps
  have fk := rim_inverse_form_on form iq' gf mk (by
    rintro _ ⟨s,rfl⟩
    rw [comp_apply,h,edge])
  obtain ⟨K,cK,iK,nK,bK,rK⟩ := extend_rim_map ck ik mk
  have zK : K 0 = 0 := norm_eq_zero.mp ((nK 0).trans norm_zero)
  have sK : MapsTo K slab slab := fun x hx => (nK x).trans_le hx
  refine ⟨d ∘ K,cd.comp cK.continuousOn sK,id'.comp iK.injOn sK,?_,?_,?_⟩
  · exact form.comp (cone_affine fk zK rK) sK
  · intro s
    rw [comp_apply,bK (mem_range_self s),h]
  · exact fun x hx => inside _ ((nK x).trans_lt hx)

end
end WeakSakuma
end
end

/-! ## PieceSplit -/
section

/-!
# Splitting a connected piece at a triangle with a free edge

Fix a triangle t containing a free edge. Among the nonempty sets of
other triangles whose only possible neighbor outside the set is t,
choose one with the smallest number of triangles. It is connected,
and any separation of its complement would disconnect the original
piece. The interface lies on the two remaining sides of t.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton) {A : Finset (Fin S.f)}

private theorem separate_at {t : Fin S.f} (ht : t ∈ A) (many : 1 < A.card) :
    ∃ L ⊆ A, t ∉ L ∧ S.dualConnected L ∧
      ∀ i u, u ∈ L → ∀ v ∈ A \ L, i ∈ S.sidesOf u → i ∈ S.sidesOf v → v = t := by
  classical
  let part := {L : Finset (Fin S.f) | L ⊆ A ∧ L.Nonempty ∧ t ∉ L ∧
    ∀ i u, u ∈ L → ∀ v ∈ A \ L, i ∈ S.sidesOf u → i ∈ S.sidesOf v → v = t}
  have start : A.erase t ∈ part := by
    refine ⟨Finset.erase_subset _ _,?_,Finset.notMem_erase _ _,?_⟩
    · rw [← Finset.card_pos,Finset.card_erase_of_mem ht]
      omega
    intro _ _ _ v hv _ _
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hv
    exact Classical.byContradiction fun ne => b (Finset.mem_erase.mpr ⟨ne,a⟩)
  obtain ⟨L,⟨sub,ne,off,border⟩,least⟩ := wellFounded_lt.has_min part ⟨_,start⟩
  refine ⟨L,sub,off,⟨ne,?_⟩,border⟩
  intro C cn cl
  by_contra no
  apply least C ?_ cl
  refine ⟨Finset.Subset.trans cl.1 sub,cn,fun h => off (cl.1 h),?_⟩
  intro i u hu v hv eu ev
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hv
  by_cases vl : v ∈ L
  · exact (no ⟨i,u,hu,v,Finset.mem_sdiff.mpr ⟨vl,b⟩,eu,ev⟩).elim
  exact border i u (cl.1 hu) v (Finset.mem_sdiff.mpr ⟨a,vl⟩) eu ev

private theorem connected_complement (conn : S.dualConnected A) {t : Fin S.f} (ht : t ∈ A)
    {L : Finset (Fin S.f)} (off : t ∉ L)
    (border : ∀ i u, u ∈ L → ∀ v ∈ A \ L, i ∈ S.sidesOf u → i ∈ S.sidesOf v → v = t) :
    S.dualConnected (A \ L) := by
  let R := A \ L
  have tr : t ∈ R := Finset.mem_sdiff.mpr ⟨ht,off⟩
  have away (C : Finset (Fin S.f)) (ne : C.Nonempty) (sub : C ⊂ R) (tc : t ∉ C) :
      ∃ i u, u ∈ C ∧ ∃ v ∈ R \ C, i ∈ S.sidesOf u ∧ i ∈ S.sidesOf v := by
    obtain ⟨i,u,cu,v,cv,eu,ev⟩ :=
      conn.2 C ne (Finset.ssubset_of_ssubset_of_subset sub Finset.sdiff_subset)
    obtain ⟨va,vc⟩ := Finset.mem_sdiff.mp cv
    have vl : v ∉ L := fun h => tc ((border i v h u (sub.1 cu) ev eu) ▸ cu)
    exact ⟨i,u,cu,v,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨va,vl⟩,vc⟩,eu,ev⟩
  refine ⟨⟨t,tr⟩,?_⟩
  intro C cn sub
  by_cases tc : t ∈ C
  · obtain ⟨i,u,hu,v,hv,eu,ev⟩ := away (R \ C) (Finset.sdiff_nonempty.mpr sub.2)
      (Finset.sdiff_ssubset sub.1 cn) (fun h => (Finset.mem_sdiff.mp h).2 tc)
    rw [Finset.sdiff_sdiff_eq_self sub.1] at hv
    exact ⟨i,v,hv,u,hu,ev,eu⟩
  exact away C cn sub tc

theorem split_piece_of_free (conn : S.dualConnected A) (free : S.free A) (many : 1 < A.card) :
    ∃ L R, L ∪ R = A ∧ Disjoint L R ∧ S.dualConnected L ∧ S.dualConnected R ∧
      ∃ t ∈ A, (S.usedEdges L ∩ S.usedEdges R).Nonempty ∧
        (S.usedEdges L ∩ S.usedEdges R) ⊆ S.sidesOf t ∧
        (S.usedEdges L ∩ S.usedEdges R).card ≤ 2 := by
  obtain ⟨a,one⟩ := free
  obtain ⟨t,only⟩ := Finset.card_eq_one.mp one
  obtain ⟨ht,at'⟩ := Finset.mem_filter.mp
    (show t ∈ A.filter (fun u => a ∈ S.sidesOf u) by rw [only]; simp)
  obtain ⟨L,sub,off,left,border⟩ := S.separate_at ht many
  let R := A \ L
  have right : S.dualConnected R := S.connected_complement conn ht off border
  have proper : L ⊂ A := ⟨sub,fun h => off (h ht)⟩
  obtain ⟨i,u,hu,v,hv,eu,ev⟩ := conn.2 L left.1 proper
  have share : (S.usedEdges L ∩ S.usedEdges R).Nonempty :=
    ⟨i,Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨u,hu,eu⟩,Finset.mem_biUnion.mpr ⟨v,hv,ev⟩⟩⟩
  have side : S.usedEdges L ∩ S.usedEdges R ⊆ S.sidesOf t := by
    intro e he
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp he
    obtain ⟨y,hy,ey⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨z,hz,ez⟩ := Finset.mem_biUnion.mp hr
    exact (border e y hy z hz ey ez) ▸ ez
  have no : a ∉ S.usedEdges L ∩ S.usedEdges R := by
    intro h
    obtain ⟨w,hw,ew⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h).1
    have mem : w ∈ A.filter (fun u => a ∈ S.sidesOf u) := Finset.mem_filter.mpr ⟨sub hw,ew⟩
    rw [only,Finset.mem_singleton] at mem
    exact off (mem ▸ hw)
  refine ⟨L,R,Finset.union_sdiff_of_subset sub,Finset.disjoint_sdiff,left,right,t,ht,share,side,?_⟩
  have bound : (S.sidesOf t).card ≤ 3 := Finset.card_le_three
  have lt := Finset.card_lt_card (show S.usedEdges L ∩ S.usedEdges R ⊂ S.sidesOf t from
    ⟨side,fun h => no (h at')⟩)
  omega

end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## PieceInduct -/
section

/-!
# Decomposing a connected collection of triangles

One or two common edges support no cycle. Exactness therefore passes to
both pieces. A shared vertex off those edges would give incompatible
vertex differences on the two pieces, contradicting exactness.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
open scoped Classical
noncomputable section

variable (S : Skeleton) {X : Type} {U : Fin S.v → Set X}

/-- A nonempty simple edge cycle has at least three edges. -/
private theorem no_short_cycle (nerve : S.Nerve U) (C : Finset (Fin S.e))
    (few : C.card ≤ 2) (cycle : ∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) : C = ∅ := by
  by_contra nonempty
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
  have even := (S.cycle_iff nerve.distinct C).mp cycle
  have all (v) (h : S.left i = v ∨ S.right i = v) :
      C.filter (fun a => S.left a = v ∨ S.right a = v) = C := by
    have pos : 0 < (C.filter (fun a => S.left a = v ∨ S.right a = v)).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
    obtain ⟨k,eq⟩ := even v
    exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have left := all (S.left i) (.inl rfl)
  have right := all (S.right i) (.inr rfl)
  have one : C = {i} := by
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hi)
    intro j hj
    have l := (Finset.mem_filter.mp (left.symm ▸ hj)).2
    have r := (Finset.mem_filter.mp (right.symm ▸ hj)).2
    apply Finset.mem_singleton.mpr
    apply nerve.unique (u := S.left i) (v := S.right i) _ (.inl ⟨rfl,rfl⟩)
    have ne := nerve.distinct i
    unfold Ends
    grind
  have h := even (S.left i)
  rw [left,one,Finset.card_singleton] at h
  exact (by decide : ¬Even 1) h

private theorem cut_exact (nerve : S.Nerve U) (tri : S.Triangles) (dis : S.Distinct)
    {L R : Finset (Fin S.f)} (ex : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R)))
    (few : (S.usedEdges L ∩ S.usedEdges R).card ≤ 2) :
    S.ExactOn L (S.usedEdges L) := by
  apply S.exact_left tri dis ex
  intro C h cyc x _
  rw [S.no_short_cycle nerve C ((Finset.card_le_card h).trans few) cyc,Finset.sum_empty]

private theorem constant_on (tri : S.Triangles) {A : Finset (Fin S.f)} (con : S.dualConnected A)
    (z : Vec S.v) (zero : ∀ i ∈ S.usedEdges A, S.d₀ z i = 0)
    {v w} (hv : v ∈ S.usedVertices A) (hw : w ∈ S.usedVertices A) : z v = z w := by
  let color (t) := z (S.left (S.i t))
  have edge (i) (h : i ∈ S.usedEdges A) : z (S.left i) = z (S.right i) :=
    (eq_neg_of_add_eq_zero_left (show z (S.left i) + z (S.right i) = 0 from zero i h)).trans
      (ZMod.neg_eq_self_mod_two _)
  have same (t) (ht : t ∈ A) (i) (h : i ∈ S.sidesOf t) : color t = z (S.left i) :=
    S.triangle_constant_on tri (fun j hj => edge j (Finset.mem_biUnion.mpr ⟨t,ht,hj⟩)) h
  have hit (v) (h : v ∈ S.usedVertices A) : ∃ t ∈ A, color t = z v := by
    obtain ⟨i,hi,p⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t,ht,q⟩ := Finset.mem_biUnion.mp hi
    refine ⟨t,ht,?_⟩
    rw [same t ht i q]
    rcases Finset.mem_insert.mp p with rfl|p
    · rfl
    rw [Finset.mem_singleton.mp p,edge i hi]
  obtain ⟨t,ht,et⟩ := hit _ hv
  obtain ⟨u,hu,eu⟩ := hit _ hw
  by_contra bad
  let C := A.filter (fun t => color t = z v)
  have sub : C ⊂ A := ⟨Finset.filter_subset _ _,fun h =>
    bad ((Finset.mem_filter.mp (h hu)).2.symm.trans eu)⟩
  obtain ⟨i,a,ha,b,hb,ia,ib⟩ := con.2 C ⟨t,Finset.mem_filter.mpr ⟨ht,et⟩⟩ sub
  obtain ⟨ma,eq⟩ := Finset.mem_filter.mp ha
  obtain ⟨mb,no⟩ := Finset.mem_sdiff.mp hb
  exact no (Finset.mem_filter.mpr ⟨mb,((same b mb i ib).trans (same a ma i ia).symm).trans eq⟩)

private theorem no_extra (tri : S.Triangles) (dis : S.Distinct)
    {L R : Finset (Fin S.f)} (cl : S.dualConnected L) (cr : S.dualConnected R)
    (ex : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R)))
    (ne : (S.usedEdges L ∩ S.usedEdges R).Nonempty) :
    S.usedVertices L ∩ S.usedVertices R ⊆
      (S.usedEdges L ∩ S.usedEdges R).biUnion (fun i => {S.left i,S.right i}) := by
  intro v hv
  by_contra missing
  have off (i) (hi : i ∈ S.usedEdges L ∩ S.usedEdges R) :
      atom v (S.left i) = 0 ∧ atom v (S.right i) = 0 := by
    have a : S.left i ≠ v := fun h => missing (Finset.mem_biUnion.mpr ⟨i,hi,by simp [h]⟩)
    have b : S.right i ≠ v := fun h => missing (Finset.mem_biUnion.mpr ⟨i,hi,by simp [h]⟩)
    simp [atom,Pi.basisFun_apply,a,b]
  have zero := LinearMap.mem_ker.mp (S.complex tri ⟨atom v,rfl⟩)
  obtain ⟨z,l,r⟩ := S.glue_labels dis ex (x := S.d₀ (atom v)) (y := 0)
    (fun t _ => congrFun zero t) (fun t _ => by rw [map_zero]; rfl) (fun i hi => by
      change atom v (S.left i) + atom v (S.right i) = 0
      rw [(off i hi).1,(off i hi).2,zero_add])
  obtain ⟨i,hi⟩ := ne
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
  obtain ⟨vl,vr⟩ := Finset.mem_inter.mp hv
  have le := S.constant_on tri cl (z - atom v)
    (fun j m => by rw [map_sub,Pi.sub_apply,l j m,sub_self]) vl
    (show S.left i ∈ S.usedVertices L from Finset.mem_biUnion.mpr ⟨i,a,by simp⟩)
  have ri := S.constant_on tri cr z r vr
    (show S.left i ∈ S.usedVertices R from Finset.mem_biUnion.mpr ⟨i,b,by simp⟩)
  rw [Pi.sub_apply,Pi.sub_apply,(off i hi).1,sub_zero,← ri] at le
  simp [atom,Pi.basisFun_apply] at le

theorem piece_induct (nerve : S.Nerve U) (tri : S.Triangles) (distinct : S.Distinct)
    (split : ∀ {B}, S.dualConnected B → S.free B → 1 < B.card →
      ∃ L R, L ∪ R = B ∧ Disjoint L R ∧ S.dualConnected L ∧ S.dualConnected R ∧
        ∃ t ∈ B, (S.usedEdges L ∩ S.usedEdges R).Nonempty ∧
          (S.usedEdges L ∩ S.usedEdges R) ⊆ S.sidesOf t ∧
          (S.usedEdges L ∩ S.usedEdges R).card ≤ 2)
    (good : Finset (Fin S.f) → Prop)
    (single : ∀ t, good {t})
    (glue : ∀ L R, Disjoint L R → S.thin (L ∪ R) →
      (∃ t ∈ L ∪ R, (S.usedEdges L ∩ S.usedEdges R).Nonempty ∧
        (S.usedEdges L ∩ S.usedEdges R) ⊆ S.sidesOf t ∧
        (S.usedEdges L ∩ S.usedEdges R).card ≤ 2) →
      S.usedVertices L ∩ S.usedVertices R =
        (S.usedEdges L ∩ S.usedEdges R).biUnion (fun i => {S.left i,S.right i}) →
      good L → good R → good (L ∪ R))
    {A : Finset (Fin S.f)} (con : S.dualConnected A) (fr : S.free A)
    (thin : S.thin A) (ex : S.ExactOn A (S.usedEdges A)) : good A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases large : 1 < A.card
    · obtain ⟨L,R,rfl,dis,cl,cr,meet⟩ := split con fr large
      obtain ⟨t,ht,ne,sub,few⟩ := meet
      obtain ⟨i,hi⟩ := ne
      obtain ⟨fl,fr⟩ := S.shared_once dis thin hi
      have tl : S.thin L := fun i =>
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans (thin i)
      have tr : S.thin R := fun i =>
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans (thin i)
      have shared : (S.usedEdges L ∩ S.usedEdges R).biUnion (fun i => {S.left i,S.right i})
          ⊆ S.usedVertices L ∩ S.usedVertices R := by
        intro v hv
        obtain ⟨i,hi,p⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,a,p⟩,Finset.mem_biUnion.mpr ⟨i,b,p⟩⟩
      have left : L ⊂ L ∪ R := by
        obtain ⟨a,ha⟩ := cr.1
        exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
          ⟨a,Finset.mem_union_right _ ha,Finset.disjoint_left.mp dis.symm ha⟩
      have right : R ⊂ L ∪ R := by
        obtain ⟨a,ha⟩ := cl.1
        exact (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
          ⟨a,Finset.mem_union_left _ ha,Finset.disjoint_left.mp dis ha⟩
      have rev : S.ExactOn (R ∪ L) (S.usedEdges (R ∪ L)) := by rw [Finset.union_comm]; exact ex
      exact glue L R dis thin ⟨t,ht,⟨i,hi⟩,sub,few⟩
        (Finset.Subset.antisymm (S.no_extra tri distinct cl cr ex ⟨i,hi⟩) shared)
        (ih L left cl ⟨i,fl⟩ tl (S.cut_exact nerve tri distinct ex few))
        (ih R right cr ⟨i,fr⟩ tr (S.cut_exact nerve tri distinct rev (by rw [Finset.inter_comm]; exact few)))
    have pos := con.1.card_pos
    obtain ⟨t,eq⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    rw [eq]
    exact single t

end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## PieceCells -/
section
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function Simplicial
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

def cells (A : Finset (Fin S.sk.f)) : Set (Set V) :=
  {s | s.Nonempty ∧ ∃ t ∈ A, s ⊆ (↑(S.T t).val : Set V)}
def lines (E : Finset (Fin S.sk.e)) : Set (Set V) :=
  {s | s.Nonempty ∧ ∃ i ∈ E, s ⊆ (↑(S.E i).val : Set V)}
abbrev border (A : Finset (Fin S.sk.f)) := S.lines (S.sk.faceBoundary A)
def regular (A : Finset (Fin S.sk.f)) : Prop :=
  ∀ v : V, ((S.sk.faceBoundary A).filter fun i => v ∈ (S.E i).val).card ≤ 2
def tips (E : Finset (Fin S.sk.e)) : Set (Set V) :=
  {s | ∃ v : V, s = {v} ∧ (E.filter fun i => v ∈ (S.E i).val).card = 1}

end
end WeakSakuma.Terminal.Numbered
end
end

/-! ## CellIntersection -/
section

/-!
# Intersections of disjoint collections of triangles

Two distinct triangles meet in at most two vertices. A shared pair of
vertices indexes an edge of both collections. A shared singleton also
lies on such an edge when the common vertices are exactly the endpoints
of the common edges.
-/

@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

/-- Any two distinct vertices of a face determine a numbered edge. -/
theorem face_pair {t : Fin S.sk.f} {a b : V} (ab : a ≠ b)
    (ha : a ∈ (S.T t).val) (hb : b ∈ (S.T t).val) :
    ∃ i, (S.E i).val = {a,b} := by
  obtain ⟨x,hx⟩ := (S.T t).property.2
  have h : ({a,b} : Finset V) ⊆ (S.T t).val := by simp [Finset.insert_subset_iff,ha,hb]
  exact ⟨S.E.symm ⟨{a,b},Finset.card_pair ab,x,fun i hi => hx i (h hi)⟩,
    by rw [Equiv.apply_symm_apply]⟩

theorem face_vertex_used {A : Finset (Fin S.sk.f)} {t : Fin S.sk.f}
    (ht : t ∈ A) {v : V} (hv : v ∈ (S.T t).val) :
    S.v.symm v ∈ S.sk.usedVertices A := by
  obtain ⟨w,hw,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset V).card < (S.T t).val.card by rw [Finset.card_singleton,(S.T t).property.1]; decide)
  obtain ⟨i,eq⟩ := S.face_pair (Finset.notMem_singleton.mp ne) hw hv
  have mem : i ∈ S.sk.usedEdges A :=
    Finset.mem_biUnion.mpr ⟨t,ht,(S.sides i t).mpr (by simp [eq,Finset.insert_subset_iff,hw,hv])⟩
  have vert : v ∈ (S.E i).val := by simp [eq]
  refine Finset.mem_biUnion.mpr ⟨i,mem,?_⟩
  simpa only [Finset.mem_insert,Finset.mem_singleton,Equiv.symm_apply_eq] using
    (S.ends i v).mp vert

theorem used_edge_cell {A : Finset (Fin S.sk.f)} {i : Fin S.sk.e}
    (hi : i ∈ S.sk.usedEdges A) {s : Set V} (ne : s.Nonempty)
    (sub : s ⊆ (↑(S.E i).val : Set V)) : s ∈ S.cells A := by
  obtain ⟨t,ht,side⟩ := Finset.mem_biUnion.mp hi
  exact ⟨ne,t,ht,fun _ h => (S.sides i t).mp side (sub h)⟩

theorem cells_inter {L R : Finset (Fin S.sk.f)} (dis : Disjoint L R)
    (verts : S.sk.usedVertices L ∩ S.sk.usedVertices R =
      (S.sk.usedEdges L ∩ S.sk.usedEdges R).biUnion (fun e => {S.sk.left e,S.sk.right e})) :
    S.cells L ∩ S.cells R = S.lines (S.sk.usedEdges L ∩ S.sk.usedEdges R) := by
  ext s
  constructor
  · rintro ⟨⟨ne,t,ht,st⟩,_,u,hu,su⟩
    refine ⟨ne,?_⟩
    obtain ⟨v,hv⟩ := ne
    by_cases single : ∀ j ∈ s, j = v
    case neg =>
      push Not at single
      obtain ⟨w,hw,n⟩ := single
      obtain ⟨i,e⟩ := S.face_pair n (st hw) (st hv)
      have inc (k) (h : s ⊆ (↑(S.T k).val : Set V)) : (S.E i).val ⊆ (S.T k).val := by
        rw [e]
        exact Finset.insert_subset_iff.mpr ⟨h hw,Finset.singleton_subset_iff.mpr (h hv)⟩
      refine ⟨i,Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨t,ht,(S.sides i t).mpr (inc _ st)⟩,
         Finset.mem_biUnion.mpr ⟨u,hu,(S.sides i u).mpr (inc _ su)⟩⟩,?_⟩
      intro z hz
      by_contra m
      have labels (k) (h : s ⊆ (↑(S.T k).val : Set V)) :
          insert z (S.E i).val = (S.T k).val :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨h hz,inc _ h⟩)
          (by rw [Finset.card_insert_of_notMem m,(S.E i).property.1,(S.T k).property.1])
      have eq := S.T.injective (Subtype.ext ((labels _ st).symm.trans (labels _ su)))
      exact Finset.disjoint_left.mp dis ht (eq.symm ▸ hu)
    have both : S.v.symm v ∈ S.sk.usedVertices L ∩ S.sk.usedVertices R :=
      Finset.mem_inter.mpr ⟨S.face_vertex_used ht (st hv),S.face_vertex_used hu (su hv)⟩
    rw [verts] at both
    obtain ⟨i,common,endpoint⟩ := Finset.mem_biUnion.mp both
    have contains : v ∈ (S.E i).val := by
      apply (S.ends i v).mpr
      simpa only [Finset.mem_insert,Finset.mem_singleton,Equiv.symm_apply_eq] using endpoint
    exact ⟨i,common,fun j hj => single j hj ▸ contains⟩
  rintro ⟨ne,i,h,sub⟩
  obtain ⟨l,r⟩ := Finset.mem_inter.mp h
  exact ⟨S.used_edge_cell l ne sub,S.used_edge_cell r ne sub⟩

end
end WeakSakuma.Terminal.Numbered
end
end

/-! ## CellSeam -/
section

/-!
# The seam cut out by one or two sides of a numbered triangle

Use the unique side of the seam or the unique side left out of it
as the hypotenuse. Its two vertices are the tips in either case.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function Simplicial
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem triangle_edges {t : Fin S.sk.f} {i : Fin S.sk.e} (hi : i ∈ S.sk.sidesOf t) :
    ∃ (a b c : V) (j k : Fin S.sk.e), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.T t).val = {a,b,c} ∧
      (S.E i).val = {b,c} ∧ (S.E j).val = {a,b} ∧ (S.E k).val = {a,c} ∧ j ≠ k ∧
      S.sk.sidesOf t = {i,j,k} := by
  have sub := (S.sides i t).mp hi
  obtain ⟨b,c,bc,e⟩ := Finset.card_eq_two.mp (S.E i).property.1
  obtain ⟨a,ha,ai⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (S.E i).val.card < (S.T t).val.card by
      rw [(S.E i).property.1,(S.T t).property.1]; decide)
  have ⟨ab,ac⟩ : a ≠ b ∧ a ≠ c := by simpa [e] using ai
  rw [e,Finset.insert_subset_iff,Finset.singleton_subset_iff] at sub
  obtain ⟨j,f⟩ := S.face_pair ab ha sub.1
  obtain ⟨k,g⟩ := S.face_pair ac ha sub.2
  have jk : j ≠ k := by
    rintro rfl
    have h : b ∈ (S.E j).val := by simp [f]
    simp [g,ab.symm,bc] at h
  refine ⟨a,b,c,j,k,ab,ac,bc,?_,e,f,g,jk,?_⟩
  · exact (Finset.eq_of_subset_of_card_le
      (show ({a,b,c} : Finset V) ⊆ (S.T t).val by simp [Finset.insert_subset_iff,ha,sub])
      ((S.T t).property.1.trans_le (Finset.card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩).ge)).symm
  have ij : i ≠ j := fun eq => ai (by rw [eq,f]; simp)
  have ik : i ≠ k := fun eq => ai (by rw [eq,g]; simp)
  refine (Finset.eq_of_subset_of_card_le ?_ (Finset.card_le_three.trans
    (Finset.card_eq_three.mpr ⟨_,_,_,ij,ik,jk,rfl⟩).ge)).symm
  exact Finset.insert_subset_iff.mpr ⟨hi,Finset.insert_subset_iff.mpr
    ⟨(S.sides j t).mpr (by simp [f,Finset.insert_subset_iff,ha,sub]),
      Finset.singleton_subset_iff.mpr ((S.sides k t).mpr (by simp [g,Finset.insert_subset_iff,ha,sub]))⟩⟩

private theorem tips_eq {J : Finset (Fin S.sk.e)} {b c : V}
    (one : ∀ v, (J.filter fun i => v ∈ (S.E i).val).card = 1 ↔ v = b ∨ v = c) :
    S.tips J = Simplicial.ends b c := by
  ext s
  simp [tips,one,Simplicial.ends,and_or_left,exists_or]

private theorem single_seam {i : Fin S.sk.e} {a b c : V} (edge : (S.E i).val = {b,c}) :
    S.lines {i} = seamCells false a b c ∧ S.tips {i} = Simplicial.ends b c := by
  constructor
  · ext s
    simp [lines,seamCells,line,edge]
  apply S.tips_eq
  intro v
  by_cases h : v = b ∨ v = c <;> simp [Finset.filter_singleton,edge,h]

private theorem pair_seam {i j : Fin S.sk.e} (ne : i ≠ j) {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : (S.E i).val = {a,b}) (f : (S.E j).val = {a,c}) :
    S.lines {i,j} = seamCells true a b c ∧ S.tips {i,j} = Simplicial.ends b c := by
  constructor
  · ext s
    simp [lines,seamCells,line,e,f,and_or_left]
  apply S.tips_eq
  intro v
  by_cases va : v = a
  · subst v
    simp [Finset.filter_insert,Finset.filter_singleton,e,f,ne,ab,ac]
  by_cases vb : v = b
  · subst v
    simp [Finset.filter_insert,Finset.filter_singleton,e,f,ab.symm,bc]
  by_cases vc : v = c
  · subst v
    simp [Finset.filter_insert,Finset.filter_singleton,e,f,ac.symm,bc.symm]
  simp [Finset.filter_insert,Finset.filter_singleton,e,f,va,vb,vc]

theorem cell_seam (J : Finset (Fin S.sk.e)) (t : Fin S.sk.f) (ne : J.Nonempty)
    (sub : J ⊆ S.sk.sidesOf t) (small : J.card ≤ 2) :
    ∃ (legs : Bool) (a b c : V), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.T t).val = {a,b,c} ∧
      S.lines J = Simplicial.seamCells legs a b c ∧ S.tips J = Simplicial.ends b c := by
  obtain ⟨i,hi,choice⟩ : ∃ i ∈ S.sk.sidesOf t, J = {i} ∨ i ∉ J ∧ J.card = 2 := by
    by_cases one : J.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
      exact ⟨i,sub (Finset.mem_singleton_self i),Or.inl rfl⟩
    obtain ⟨u,v,w⟩ := S.dis t
    have size : (S.sk.sidesOf t).card = 3 := Finset.card_eq_three.mpr ⟨_,_,_,u,v,w,rfl⟩
    obtain ⟨i,h,n⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_lt
      (show 2 < (S.sk.sidesOf t).card from size.symm ▸ Nat.lt_succ_self 2))
    exact ⟨i,h,Or.inr ⟨n,le_antisymm small (lt_of_le_of_ne (Finset.card_pos.mpr ne)
      (Ne.symm one))⟩⟩
  obtain ⟨a,b,c,j,k,ab,ac,bc,tr,e,f,g,jk,s⟩ := S.triangle_edges hi
  rcases choice with rfl|⟨out,two⟩
  · exact ⟨false,a,b,c,ab,ac,bc,tr,S.single_seam e⟩
  have eq : J = {j,k} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [two,Finset.card_pair jk])
    intro l hl
    have m := sub hl
    rw [s,Finset.mem_insert] at m
    exact m.resolve_left (fun eq => out (eq ▸ hl))
  rw [eq]
  exact ⟨true,a,b,c,ab,ac,bc,tr,S.pair_seam jk ab ac bc f g⟩

end
end WeakSakuma.Terminal.Numbered
end
end

/-! ## CellSingle -/
section

/-!
# One triangle as a piece

The edge numbering records each side by its two vertex labels. On a
single triangle the boundary consists of all three sides, and every
vertex misses at least one of these sides.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function Simplicial
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem single_boundary (t : Fin S.sk.f) : S.sk.faceBoundary {t} = S.sk.sidesOf t := by
  ext i
  by_cases h : i ∈ S.sk.sidesOf t <;> simp [Skeleton.faceBoundary,Finset.filter_singleton,h]

theorem cell_single (t : Fin S.sk.f) :
    S.regular {t} ∧ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.T t).val = {a,b,c} ∧
      S.cells {t} = face a b c ∧ S.border {t} = rimCells a b c := by
  let i := S.sk.i t
  obtain ⟨a,b,c,j,k,ab,ac,bc,labels,e,f,g,_,edges⟩ :=
    S.triangle_edges (show i ∈ S.sk.sidesOf t by simp [Skeleton.sidesOf,i])
  refine ⟨?_,a,b,c,ab,ac,bc,labels,?_,?_⟩
  · intro v
    rw [S.single_boundary,edges]
    have miss : ∃ l ∈ ({i,j,k} : Finset _), v ∉ (S.E l).val := by
      by_cases va : v = a
      · exact ⟨i,by simp,by simp [e,va,ab,ac]⟩
      by_cases vb : v = b
      · exact ⟨k,by simp,by simp [g,vb,ab.symm,bc]⟩
      exact ⟨j,by simp,by simp [f,va,vb]⟩
    obtain ⟨l,h,n⟩ := miss
    exact Nat.le_of_lt_succ ((Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)
      |>.mpr ⟨l,h,fun m => n (Finset.mem_filter.mp m).2⟩)).trans_le Finset.card_le_three)
  · ext s
    simp [cells,face,labels]
  rw [border,S.single_boundary,edges]
  ext s
  simp [lines,e,f,g,rimCells,line,and_or_left,or_assoc,or_comm]

end
end WeakSakuma.Terminal.Numbered
end
end

/-! ## CellParity -/
section

/-!
# Parity of the borders of numbered pieces

Every vertex has even degree in a face boundary. Where two disjoint
collections meet along an edge, thinness gives exactly one triangle on
each side. Those edges cancel from the border of the union.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem degree_even (A : Finset (Fin S.sk.f)) (v : V) :
    Even (((S.sk.faceBoundary A).filter fun i => v ∈ (S.E i).val).card) := by
  obtain ⟨j,rfl⟩ := S.v.surjective v
  obtain ⟨C,fill,even⟩ := S.sk.boundary_even S.tri S.dis S.nerve.distinct A
  have eq : S.sk.faceBoundary A = C := by
    ext i
    simp only [Skeleton.faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    exact S.sk.fill_parity S.dis fill i
  have filters : (C.filter fun i => S.v j ∈ (S.E i).val) =
      C.filter fun i => S.sk.left i = j ∨ S.sk.right i = j := by
    ext i
    simp only [Finset.mem_filter,S.ends,S.v.injective.eq_iff]
    exact and_congr_right fun _ => or_congr eq_comm eq_comm
  rw [eq,filters]
  exact even j

theorem boundary_used (A : Finset (Fin S.sk.f)) :
    S.sk.faceBoundary A ⊆ S.sk.usedEdges A := by
  intro i hi
  have p : Odd (A.filter fun t => i ∈ S.sk.sidesOf t).card := (Finset.mem_filter.mp hi).2
  obtain ⟨t,ht⟩ := Finset.card_pos.mp p.pos
  exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mp ht⟩

theorem border_union {L R : Finset (Fin S.sk.f)} (dis : Disjoint L R)
    (thin : S.sk.thin (L ∪ R)) :
    let J := S.sk.usedEdges L ∩ S.sk.usedEdges R
    S.sk.faceBoundary L ∩ S.sk.faceBoundary R = J ∧
      S.sk.faceBoundary (L ∪ R) = (S.sk.faceBoundary L ∪ S.sk.faceBoundary R) \ J := by
  have common : S.sk.faceBoundary L ∩ S.sk.faceBoundary R = S.sk.usedEdges L ∩ S.sk.usedEdges R := by
    refine Finset.Subset.antisymm (Finset.inter_subset_inter (S.boundary_used L)
      (S.boundary_used R)) ?_
    intro i hi
    obtain ⟨a,b⟩ := S.sk.shared_once dis thin hi
    simp [Skeleton.faceBoundary,a,b]
  refine ⟨common,?_⟩
  rw [← common]
  ext i
  have dj := Disjoint.mono
    (Finset.filter_subset (fun t => i ∈ S.sk.sidesOf t) L) (Finset.filter_subset (fun t => i ∈ S.sk.sidesOf t) R) dis
  simp only [Skeleton.faceBoundary,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union,
    Finset.mem_filter,Finset.mem_univ,true_and,Finset.filter_union,
    Finset.card_union_of_disjoint dj,Nat.odd_add,← Nat.not_odd_iff_even]
  tauto

end
end WeakSakuma.Terminal.Numbered
end
end

/-! ## CellJoin -/
section

/-!
# Joining two regular triangle collections along their common edges

At a shared vertex each border contributes two incident edges.
The common edges cancel in pairs. Thus precisely the tips of the
shared edge set remain on the new border. Away from that set each
vertex belongs to at most one of the two collections.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function
open scoped Classical
noncomputable section

variable {V X : Type} {U : V → Set X} (S : Numbered U)

private abbrev incident (v : V) (A : Finset (Fin S.sk.e)) :=
  A.filter fun i => v ∈ (S.E i).val

private theorem incident_pos (v : V) (A : Finset (Fin S.sk.e)) :
    0 < (S.incident v A).card ↔ {v} ∈ S.lines A := by
  simp [incident,Finset.card_pos,Finset.Nonempty,lines]

private theorem degree_join {A B J C : Finset (Fin S.sk.e)}
    (inter : A ∩ B = J) (eq : C = (A ∪ B) \ J) (v : V)
    (ra : (S.incident v A).card ≤ 2) (rb : (S.incident v B).card ≤ 2)
    (ea : Even (S.incident v A).card) (eb : Even (S.incident v B).card)
    (meet : 0 < (S.incident v A).card → 0 < (S.incident v B).card →
      0 < (S.incident v J).card) :
    (S.incident v C).card ≤ 2 ∧ (0 < (S.incident v J).card →
      (0 < (S.incident v C).card ↔ (S.incident v J).card = 1)) := by
  have ij : S.incident v A ∩ S.incident v B = S.incident v J := by
    simp only [incident,← inter,Finset.filter_inter_distrib]
  have cj : S.incident v C = (S.incident v A ∪ S.incident v B) \ S.incident v J := by
    rw [eq]
    ext i
    simp only [incident,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    tauto
  have a : S.incident v J ⊆ S.incident v A := ij ▸ Finset.inter_subset_left
  have b : S.incident v J ⊆ S.incident v B := ij ▸ Finset.inter_subset_right
  have la := Finset.card_le_card a
  have lb := Finset.card_le_card b
  have sum := Finset.card_union_add_card_inter (S.incident v A) (S.incident v B)
  rw [ij] at sum
  have diff := Finset.card_sdiff_add_card_eq_card (a.trans
    (Finset.subset_union_left (s₂ := S.incident v B)))
  rw [← cj] at diff
  rw [Nat.even_iff] at ea eb
  omega

private theorem common_line_point {i j : Fin S.sk.e} (diff : i ≠ j)
    {s : Set V} (ne : s.Nonempty) (hi : s ⊆ (↑(S.E i).val : Set V))
    (hj : s ⊆ (↑(S.E j).val : Set V)) : ∃ v, s = {v} := by
  obtain ⟨v,hv⟩ := ne
  refine ⟨v,Set.eq_singleton_iff_unique_mem.mpr ⟨hv,?_⟩⟩
  intro w hw
  by_contra d
  have same (k : Fin S.sk.e) (hk : s ⊆ (↑(S.E k).val : Set V)) :
      ({w,v} : Finset V) = (S.E k).val :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨hk hw,Finset.singleton_subset_iff.mpr (hk hv)⟩)
      (by rw [Finset.card_pair d,(S.E k).property.1])
  exact diff (S.E.injective (Subtype.ext ((same i hi).symm.trans (same j hj))))

private theorem lines_join {A B J C : Finset (Fin S.sk.e)}
    (eq : C = (A ∪ B) \ J)
    (deg : ∀ v : V, 0 < (S.incident v J).card →
      (0 < (S.incident v C).card ↔ (S.incident v J).card = 1)) :
    S.lines C = (S.lines A ∪ S.lines B) \ (S.lines J \ S.tips J) := by
  ext s
  constructor
  · rintro ⟨ne,i,hi,h⟩
    have m := hi
    rw [eq,Finset.mem_sdiff,Finset.mem_union] at m
    refine ⟨m.1.imp (fun a => ⟨ne,i,a,h⟩) (fun b => ⟨ne,i,b,h⟩),?_⟩
    rintro ⟨⟨_,j,hj,g⟩,out⟩
    have d : i ≠ j := fun e => m.2 (e.symm ▸ hj)
    obtain ⟨v,rfl⟩ := S.common_line_point d ne h g
    have p := (S.incident_pos v J).mpr ⟨ne,j,hj,g⟩
    exact out ⟨v,rfl,(deg v p).mp ((S.incident_pos v C).mpr ⟨ne,i,hi,h⟩)⟩
  rintro ⟨ab,avoid⟩
  have inc : s ∈ S.lines (A ∪ B) := by
    rcases ab with ⟨ne,i,hi,h⟩|⟨ne,i,hi,h⟩
    · exact ⟨ne,i,Finset.mem_union_left _ hi,h⟩
    exact ⟨ne,i,Finset.mem_union_right _ hi,h⟩
  obtain ⟨ne,i,hi,h⟩ := inc
  by_cases m : i ∈ J
  · have tip : s ∈ S.tips J := by_contra fun n => avoid ⟨⟨ne,i,m,h⟩,n⟩
    obtain ⟨v,rfl,p⟩ := tip
    have pos : 0 < (S.incident v J).card := p.symm ▸ (by decide : 0 < (1:ℕ))
    exact (S.incident_pos v C).mp ((deg v pos).mpr p)
  exact ⟨ne,i,by rw [eq]; exact Finset.mem_sdiff.mpr ⟨hi,m⟩,h⟩

theorem cell_join {L R : Finset (Fin S.sk.f)} (dis : Disjoint L R)
    (thin : S.sk.thin (L ∪ R))
    (verts : S.sk.usedVertices L ∩ S.sk.usedVertices R =
      (S.sk.usedEdges L ∩ S.sk.usedEdges R).biUnion (fun i => {S.sk.left i,S.sk.right i}))
    (regL : S.regular L) (regR : S.regular R) :
    let J := S.sk.usedEdges L ∩ S.sk.usedEdges R
    S.regular (L ∪ R) ∧ S.lines J ⊆ S.border L ∩ S.border R ∧
      S.border (L ∪ R) = (S.border L ∪ S.border R) \ (S.lines J \ S.tips J) := by
  let J := S.sk.usedEdges L ∩ S.sk.usedEdges R
  obtain ⟨common,eq⟩ := S.border_union dis thin
  have used (A) (v : V) (p : 0 < (S.incident v (S.sk.faceBoundary A)).card) :
      {v} ∈ S.cells A := by
    obtain ⟨ne,i,h,m⟩ := (S.incident_pos v _).mp p
    exact S.used_edge_cell (S.boundary_used _ h) ne m
  have meet (v : V) (a : 0 < (S.incident v (S.sk.faceBoundary L)).card)
      (b : 0 < (S.incident v (S.sk.faceBoundary R)).card) : 0 < (S.incident v J).card := by
    rw [S.incident_pos,show S.lines J = _ from (S.cells_inter dis verts).symm]
    exact ⟨used L v a,used R v b⟩
  have proof (v : V) := S.degree_join common eq v (regL v) (regR v)
    (S.degree_even L v) (S.degree_even R v) (meet v)
  refine ⟨fun v => (proof v).1,?_,S.lines_join eq (fun v => (proof v).2)⟩
  rintro s ⟨ne,i,hi,h⟩
  obtain ⟨a,b⟩ := Finset.mem_inter.mp (common.symm ▸ hi)
  exact ⟨⟨ne,i,a,h⟩,⟨ne,i,b,h⟩⟩

end
end WeakSakuma.Terminal.Numbered
end
end

/-! ## StarChart -/
section

/-!
# Realizing each triangular overlap by a closed simplex

The point label is the set of vertex stars containing it. In a chosen
triangle the two simplex coordinates are recovered by evaluating the
barycentric coordinates at its second and third vertices.
-/

@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Function Topology Radial Terminal
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X]
    (K : Tower.Complex V) (e : ↥K.points ≃ₜ X)

/-- The same barycentric chart works in the source disk and in a vertex link.
Recording its coordinates also gives the affine formula whenever the projection
is linear on each simplex. -/
theorem star_coordinates [DecidableEq V] {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : X) (hx : ∀ i ∈ ({a,b,c} : Set V), 0 < (e.symm x).val i) :
    ∃ t : Simplicial.Chart (fun y => {i | 0 < (e.symm y).val i}) a b c,
      ∀ w : Simplex, (e.symm (t.f w)).val = fun i =>
        (if i = a then 1 - (w.val.1 + w.val.2) else 0) +
        (if i = b then w.val.1 else 0) + (if i = c then w.val.2 else 0) := by
  have pos (y : X) (i : V) : 0 < (e.symm y).val i ↔ (e.symm y).val i ≠ 0 :=
    (K.nonneg _ (e.symm y).property i).lt_iff_ne.trans ne_comm
  let mark (y : X) := {i | 0 < (e.symm y).val i}
  let u (w : Simplex) (i : V) :=
    (if i = a then 1 - (w.val.1 + w.val.2) else 0) +
    (if i = b then w.val.1 else 0) + (if i = c then w.val.2 else 0)
  have outside (w : Simplex) (i : V) (h : i ∉ ({a,b,c} : Set V)) : u w i = 0 := by
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
    simp [u,h.1,h.2.1,h.2.2]
  have mem (w : Simplex) : u w ∈ K.points := by
    apply K.face _ (e.symm x).property
    · intro i
      obtain ⟨m,n,k⟩ := w.property
      exact add_nonneg (add_nonneg (ite_nonneg (sub_nonneg.mpr k) le_rfl)
        (ite_nonneg m le_rfl)) (ite_nonneg n le_rfl)
    · simp [u,Finset.sum_add_distrib,add_assoc,sub_add_cancel]
    intro i h
    apply outside
    intro hi
    exact ((pos x i).mp (hx i hi)) h
  let g : Simplex → ↥K.points := fun w => ⟨u w,mem w⟩
  have cont : Continuous g := by
    have form : u = fun w : Simplex => (1 - (w.val.1 + w.val.2)) • vertex a +
        w.val.1 • vertex b + w.val.2 • vertex c := by
      funext w i
      simp [u,vertex,mul_ite]
    apply Continuous.subtype_mk
    rw [form]
    fun_prop
  have wa (w : Simplex) : u w a = 1 - (w.val.1 + w.val.2) := by simp [u,ab,ac]
  have wb (w : Simplex) : u w b = w.val.1 := by simp [u,ab.symm,bc]
  have wc (w : Simplex) : u w c = w.val.2 := by simp [u,ac.symm,bc.symm]
  let map := e ∘ g
  have emb : IsEmbedding map := by
    let read := fun z : ↥K.points => (z.val b,z.val c)
    have eq : read ∘ g = Subtype.val := funext fun w => Prod.ext (wb w) (wc w)
    apply e.isEmbedding.comp
    apply IsEmbedding.of_comp cont (g := read) (((continuous_apply b).comp continuous_subtype_val).prodMk
      ((continuous_apply c).comp continuous_subtype_val))
    rw [eq]
    exact .subtypeVal
  have label (w : Simplex) (i : V) :
      i ∈ mark (map w) ↔
        (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨ (i = b ∧ w.val.1 ≠ 0) ∨
          (i = c ∧ w.val.2 ≠ 0) := by
    change 0 < (e.symm (e (g w))).val i ↔ _
    rw [pos,e.symm_apply_apply]
    change u w i ≠ 0 ↔ _
    by_cases ia : i = a
    · subst i
      rw [wa,ne_eq,sub_eq_zero,eq_comm]
      simp [ab,ac]
    by_cases ib : i = b
    · subst i
      simp [wb,ab.symm,bc]
    by_cases ic : i = c
    · subst i
      simp [wc,ac.symm,bc.symm]
    simp [u,ia,ib,ic]
  refine ⟨⟨ab,ac,bc,map,emb,?_,label⟩,
    fun w => congrArg Subtype.val (e.symm_apply_apply (g w))⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w,rfl⟩
    refine ⟨K.star_exists e _,fun i hi => ?_⟩
    exact ((label w i).mp hi).imp And.left (fun h => h.imp And.left And.left)
  intro y hy
  have sub : mark y ⊆ {a,b,c} := hy.2
  let z := e.symm y
  have out (i : V) (h : i ∉ ({a,b,c} : Set V)) : z.val i = 0 :=
    by_contra fun ne => h (sub ((pos y i).mpr ne))
  have sum : z.val a + (z.val b + z.val c) = 1 := by
    have tot : ∑ i ∈ ({a,b,c} : Finset V), z.val i = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ h => out i (by simpa using h))).trans
        (K.total _ z.property)
    simpa [ab,ac,bc] using tot
  have nn := K.nonneg _ z.property
  let w : Simplex := ⟨(z.val b,z.val c),nn b,nn c,by
    change z.val b + z.val c ≤ 1
    exact (le_add_of_nonneg_left (nn a)).trans_eq sum⟩
  have val : g w = z := by
    apply Subtype.ext
    funext i
    change u w i = z.val i
    by_cases ia : i = a
    · rw [ia,wa]
      change 1 - (z.val b + z.val c) = z.val a
      exact sub_eq_of_eq_add sum.symm
    by_cases ib : i = b
    · rw [ib,wb]
    by_cases ic : i = c
    · rw [ic,wc]
    have miss : i ∉ ({a,b,c} : Set V) := by simp [ia,ib,ic]
    rw [outside _ _ miss,out _ miss]
  exact ⟨w,(congrArg e val).trans (e.apply_symm_apply y)⟩

end
end WeakSakuma.Tower.Complex

namespace WeakSakuma.FlatLoop
open Set Function Topology Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)
open Terminal
def mark (x : X) : Set D.V := {i | x ∈ D.star i}

theorem mark_nonempty (x : X) : (D.mark x).Nonempty := D.K.star_exists D.e x

end
end WeakSakuma.FlatLoop
end
end

/-! ## RecognizeDisk -/
section

/-!
# Disk recognition by splitting sets of triangles

Induction cuts a piece along one side or two consecutive sides of a
triangle. Exactness excludes further common vertices. This
makes the combinatorial seam an actual arc in the underlying space.
The image of the resulting disk is precisely the selected subcomplex.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Terminal Simplicial
open scoped Classical
noncomputable section

namespace Terminal.Numbered
variable {V X : Type} [TopologicalSpace X] [T2Space X] {U : V → Set X}
    (S : Numbered U) (mark : X → Set V)

omit [TopologicalSpace X] [T2Space X] in
theorem cells_union (L R : Finset (Fin S.sk.f)) : S.cells (L ∪ R) = S.cells L ∪ S.cells R := by
  ext s
  simp only [cells,Set.mem_setOf_eq,Set.mem_union,Finset.mem_union]
  grind

end Terminal.Numbered

namespace FlatLoop
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)

theorem line_trace (N : Numbered D.star) (em : IsClosedEmbedding γ) :
    range γ = D.mark ⁻¹' N.lines (D.curveEdges N.sk N.v) := by
  rw [D.edge_trace N.sk N.v N.nerve em]
  ext x
  simp only [mem_iUnion,mem_preimage,Numbered.lines,mem_setOf_eq]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨D.mark_nonempty x,i,hi,fun v hv =>
      (N.ends i v).mpr (h v ((D.in_star_iff x v).mp hv))⟩
  rintro ⟨_,i,hi,h⟩
  exact ⟨i,hi,fun v hv => (N.ends i v).mp (h ((D.in_star_iff x v).mpr hv))⟩

end FlatLoop

end
end WeakSakuma
end
end

/-! ## PLFace -/
section
@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function HalfSquare
noncomputable section
def BoxForm (g : Box → R3) : Prop :=
  ∃ d : Plane → R3, Tame.Poly.Form slab d ∧ ∀ x : Box, d x.val = g x

def SideForm (g : Side → R3) : Prop :=
  ∃ d : Plane → R3, Tame.Poly.Form slab d ∧ ∀ x : Side, d (x.val,-1) = g x

def PLFace {X : Type} [TopologicalSpace X] (q : X → R3) (U B : Set X) : Prop :=
  ∃ f : Box → X, IsClosedEmbedding f ∧ range f = U ∧ range (f ∘ edge) = B ∧ BoxForm (q ∘ f)

def SimplexForm (g : Simplex → R3) : Prop :=
  ∃ d : Plane → R3, Tame.Poly.Form slab d ∧ ∀ x : Simplex, d x.val = g x

end
end WeakSakuma.Terminal
end
end

/-! ## PLTriangle -/
section

/-!
# A triangular face and its two possible seams

The square-to-simplex map has two affine pieces. The path traversing
the two legs switches at their common vertex. In both constructions
the finite formulas are preserved under composition.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Tame.Poly Set Function Topology Metric HalfSquare
noncomputable section

private theorem simplex_small (w : Simplex) : w.val ∈ slab := by
  obtain ⟨a,b,c⟩ := w.property
  simp only [slab,mem_setOf,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem tri_small : MapsTo triCoord slab slab := by
  intro x hx
  let p : Box := ⟨x,by rw [mem_closedBall,dist_zero_right]; exact hx⟩
  exact simplex_small (tri p)

private theorem tri_form {f : Simplex → R3} (p : SimplexForm f) :
    BoxForm (f ∘ tri) := by
  obtain ⟨d,h,e⟩ := p
  have a := (Writes.ident slab id).fst
  have b := (Writes.ident slab id).snd
  have form {g : Plane → ℝ} (u : Form slab g) :
      Form slab (fun x => (2*g x + 1 - min x.1 x.2)/4) := by
    apply ((((u.mul 2).add (Writes.const slab id (1:ℝ))).sub (a.mn b)).mul (1/4)).congr
    intro x _
    exact one_div_mul_eq_div _ _
  exact ⟨d ∘ triCoord,h.comp ((form a).prod (form b)) tri_small,fun x => e (tri x)⟩

theorem Simplicial.Chart.pl_face {V X : Type} [TopologicalSpace X] [T2Space X]
    {q : X → R3} {mark : X → Set V} {a b c : V}
    (t : Simplicial.Chart mark a b c) (p : SimplexForm (q ∘ t.f)) :
    PLFace q (mark ⁻¹' Simplicial.face a b c) (mark ⁻¹' Simplicial.rimCells a b c) := by
  have e := (t.emb.continuous.comp tri_cont).isClosedEmbedding
    (t.emb.injective.comp tri_left.injective)
  refine ⟨t.f ∘ tri,e,(tri_right.surjective.range_comp t.f).trans t.image,?_,tri_form p⟩
  rw [← t.preimage Simplicial.rim_sub t.rim]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨tri (edge x),(tri_edge _).mpr (by
      change ‖x.val‖ = 1
      simpa only [mem_sphere,dist_zero_right] using x.property),rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨x,rfl⟩ := tri_right.surjective w
  have m : x.val ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact (tri_edge _).mp hw
  exact ⟨⟨x.val,m⟩,rfl⟩

theorem SimplexForm.path {f : Simplex → R3} (p : SimplexForm f) (legs : Bool) :
    SideForm (f ∘ Simplicial.path legs) := by
  obtain ⟨d,h,e⟩ := p
  let k (x : Plane) := if legs then (max x.1 0,max (-x.1) 0) else
    ((1+x.1)/2,(1-x.1)/2)
  have sub : MapsTo k slab slab := by
    intro x hx
    have r : x.1 ∈ Icc (-1:ℝ) 1 := by
      simp only [slab,mem_setOf,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hx
      exact abs_le.mp hx.1
    exact simplex_small (Simplicial.path legs ⟨x.1,r⟩)
  refine ⟨d ∘ k,h.comp ?_ sub,fun x => e (Simplicial.path legs x)⟩
  have a := (Writes.ident slab id).fst
  have b : Form slab (fun _ => (1:ℝ)) := Writes.const slab id 1
  cases legs
  · refine (((b.add a).mul (1/2)).prod ((b.sub a).mul (1/2))).congr ?_
    intro x _
    dsimp [k]
    ext <;> ring
  exact (a.mx (Writes.const _ id 0)).prod (a.neg.mx (Writes.const _ id 0))

end
end WeakSakuma.Terminal
end
end

/-! ## PLCone -/
section

/-!
# Coning the finite affine inverse of a rim map
-/
@[expose] public section
namespace WeakSakuma
open Tame.Poly Set Topology Function Radial Metric
noncomputable section

namespace Terminal.HalfSquare

theorem pl_cone (e : Rim ≃ₜ Rim) {k : Plane → Plane}
    (eq : ∀ x : Rim, k x.val = (e x).val) :
    ∃ E : Box ≃ₜ Box, (∀ x : Rim, E (edge x) = edge (e x)) ∧
      (Form (range rim) k → ∃ K : Plane → Plane, (∀ x : Box, K x.val = (E x).val) ∧
        Form slab K) := by
  have im (x : Rim) : x.val ∈ range rim := by
    obtain ⟨s,rfl⟩ := square.surjective x
    exact mem_range_self (f := rim) s
  have cont : ContinuousOn k (range rim) := by
    rw [show range rim = sphere (0 : Plane) 1 from
      Set.Subset.antisymm (by rintro _ ⟨s,rfl⟩; exact (square s).property)
        (fun x hx => im ⟨x,hx⟩)]
    apply continuousOn_iff_continuous_restrict.mpr
    exact e.continuous.subtype_val.congr (fun x => (eq x).symm)
  have inj : InjOn k (range rim) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ h
    have d := (eq (square s)).symm.trans (h.trans (eq (square t)))
    exact congrArg Subtype.val (e.injective (Subtype.ext d))
  have into : MapsTo k (range rim) (range rim) := by
    rintro _ ⟨s,rfl⟩
    exact (eq (square s)).symm ▸ im (e (square s))
  obtain ⟨K,cK,iK,nK,bK,rK⟩ := extend_rim_map cont inj into
  have zK : K 0 = 0 := norm_eq_zero.mp ((nK 0).trans norm_zero)
  have onto : Surjective K := by
    intro y
    by_cases h : y = 0
    · exact ⟨0,zK.trans h.symm⟩
    have hy := norm_pos_iff.mpr h
    let t : Rim := square (angle y hy)
    let x := e.symm t
    have n : ‖‖y‖ • x.val‖ = ‖y‖ := by
      have u : ‖x.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using x.property
      rw [norm_smul_of_nonneg hy.le,u,mul_one]
    refine ⟨‖y‖ • x.val,?_⟩
    rw [rK _ (n.symm ▸ hy),n,inv_smul_smul₀ hy.ne',eq,show e x = t from e.apply_symm_apply t]
    change ‖y‖ • rim (angle y hy) = y
    rw [rim_angle,smul_inv_smul₀ hy.ne']
  let f : Box → Box := fun x => ⟨K x.val,by
    simpa only [mem_closedBall,dist_zero_right,nK] using x.property⟩
  have cf : Continuous f := (cK.comp continuous_subtype_val).subtype_mk _
  have bf : Bijective f := by
    refine ⟨fun x y h => Subtype.ext (iK (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx⟩ := onto y.val
    have b : x ∈ closedBall (0 : Plane) 1 := by
      have h : ‖y.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using y.property
      rw [mem_closedBall,dist_zero_right,← nK,hx]
      exact h
    exact ⟨⟨x,b⟩,Subtype.ext hx⟩
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bf) cf
  exact ⟨E,fun x => Subtype.ext ((bK (im x)).trans (eq x)),fun h =>
    ⟨K,fun _ => rfl,cone_affine h zK rK⟩⟩

end Terminal.HalfSquare
end
end WeakSakuma
end
end

/-! ## AngularArc -/
section

/-!
# An arc extension affine in angle on the complementary path

The prescribed bottom edge may have arbitrary speed. Extend its real
lift by an affine function on the remaining three quarters of the
period. The inverse parameter on that part is the square coordinate
of the opposite point.
-/
@[expose] public section
namespace WeakSakuma.Terminal.HalfSquare
open Tame.Poly Set Topology Function
noncomputable section

/-- Extend an arbitrary parametrized arc from the bottom side of a square.
The map on the rest of the rim has finite
affine formulas. -/
theorem pl_arc_extension {u : Side → Rim} (eu : IsEmbedding u) :
    ∃ e : Rim ≃ₜ Rim, (∀ s : Side, e (bottom s) = u s) ∧
      ∀ k : Plane → Plane, (∀ x : Rim, k x.val = (e x).val) →
        Form (range rim \ range (fun s : Side => (bottom s).val)) k := by
  obtain ⟨g,hg,A,B,m⟩ := arc_extension
    (square.symm.continuous.comp (eu.continuous.comp side_cont))
    (square.symm.injective.comp (eu.injective.comp side_bij.1))
  let e := (start.symm.trans g).trans square
  refine ⟨e,?_,?_⟩
  · intro s
    obtain ⟨t,rfl⟩ := side_bij.2 s
    change square (g (start.symm (bottom (side t)))) = u (side t)
    rw [← start_side,start.symm_apply_apply,hg]
    exact square.apply_symm_apply _
  intro k hk
  have p : Form (range rim) (fun x => squareRead (-x)) :=
    (squareRead_form univ).comp (Writes.ident (range rim) id).neg (mapsTo_univ _ _)
  refine ((rim_form ((Writes.const _ id A).add (p.mul B))
    (isCompact_range rim_cont)).mono sdiff_subset).congr ?_
  intro x hx
  obtain ⟨s,rfl⟩ := hx.1
  obtain ⟨t,ht,eq⟩ := AddCircle.eq_coe_Ico (start.symm (square s))
  have h : start (modOne t) = square s := (congrArg start eq).trans (start.apply_symm_apply _)
  have high : 1/4 < t := by
    by_contra! small
    have p : (0:ℝ) < 4 := by norm_num
    let a : I := ⟨4*t,(unitInterval.mul_pos_mem_iff p).mpr ⟨ht.1,small⟩⟩
    have at' : a.val/4 = t := mul_div_cancel_left₀ _ p.ne'
    apply hx.2
    refine ⟨side a,?_⟩
    change (bottom (side a)).val = rim s
    rw [← start_side,at',h]
    rfl
  have ht' : t ∈ Ioo (1/4:ℝ) 1 := ⟨high,ht.2⟩
  have read : squareRead (-(start (modOne t)).val) = t := by
    change squareRead (- -(square (modOne t)).val) = t
    unfold modOne
    rw [neg_neg,square_apply ⟨ht.1,ht.2.le⟩,squareRead_left ht]
  change rim (modOne (A + B * squareRead (-(square s).val))) = k (square s).val
  rw [hk,← h,read]
  change _ = rim (g (start.symm (start (modOne t))))
  rw [start.symm_apply_apply,m t ht']

end
end WeakSakuma.Terminal.HalfSquare
end
end

/-! ## PLArc -/
section

/-!
# Matching a polygonal arc on a square face

Pull the prescribed arc back to the old rim. On the bottom side, the
projected face determines the new parameters by finite affine formulas.
The complementary arc has its own affine parametrization. Coning the
combined rim map preserves the image of the face and its entire boundary.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Tame.Poly Set Topology Function HalfSquare Metric
noncomputable section

private theorem rim_val_mem (x : Rim) : x.val ∈ range rim := by
  obtain ⟨s,rfl⟩ := square.surjective x
  exact ⟨s,rfl⟩

private theorem box_val_mem (x : Box) : x.val ∈ slab := by
  simpa only [mem_closedBall,dist_zero_right] using! x.property

theorem BoxForm.reparametrize {f : Box → R3} (h : BoxForm f) {E : Box → Box}
    {K : Plane → Plane} (rep : ∀ x : Box, K x.val = (E x).val)
    (p : Form slab K) :
    BoxForm (f ∘ E) := by
  obtain ⟨d,fd,ed⟩ := h
  have sub : MapsTo K slab slab := by
    intro x hx
    let z : Box := ⟨x,by simpa only [mem_closedBall,dist_zero_right] using! hx⟩
    change K z.val ∈ slab
    rw [rep]
    exact box_val_mem _
  refine ⟨d ∘ K,fd.comp p sub,fun x => ?_⟩
  rw [comp_apply,rep,ed,comp_apply]

/-- Prescribe the bottom side of a PL face while preserving the support and boundary. -/
theorem PLFace.align {X : Type} [TopologicalSpace X] [T2Space X] {q : X → R3} {U B : Set X}
    (h : PLFace q U B) (inj : Injective q ∨ q = 0) {a : Side → X} (ea : IsEmbedding a)
    (sub : range a ⊆ B) (pl : SideForm (q ∘ a)) :
    ∃ f : Box → X, IsClosedEmbedding f ∧ range f = U ∧ range (f ∘ edge) = B ∧
      BoxForm (q ∘ f) ∧ ∀ s, f (edge (bottom s)) = a s := by
  classical
  obtain ⟨f,ef,rf,bf,ff⟩ := h
  have pull (s : Side) : ∃ t : Rim, f (edge t) = a s := by
    change a s ∈ range (f ∘ edge)
    rw [bf]
    exact sub (mem_range_self _)
  choose u hu using pull
  have eu : IsEmbedding u := (ef.isEmbedding.comp edge_emb).of_comp_iff.mp
    (by rw [show (f ∘ edge) ∘ u = a from funext hu]; exact ea)
  obtain ⟨e,eb,outer_form⟩ := pl_arc_extension eu
  let k (x : Plane) := if hx : x ∈ sphere (0 : Plane) 1 then (e ⟨x,hx⟩).val else 0
  have ke (x : Rim) : k x.val = (e x).val := dif_pos x.property
  let S := range (fun s : Side => (bottom s).val)
  have hit (s : Side) : f (edge (e (bottom s))) = a s := by rw [eb,hu]
  obtain ⟨E,ee,form⟩ := pl_cone e ke
  refine ⟨f ∘ E,ef.comp E.isClosedEmbedding,(E.surjective.range_comp f).trans rf,?_,?_,?_⟩
  · rw [show (f ∘ E) ∘ edge = (f ∘ edge) ∘ e from
        funext (fun t => congrArg f (ee t)),e.surjective.range_comp,bf]
  case refine_3 => intro s; rw [comp_apply,ee,hit]
  rcases inj with inj|rfl
  case inr =>
    exact ⟨fun _ => 0,Writes.const _ id 0,
      fun _ => rfl⟩
  have bottom_form : Form S k := by
    obtain ⟨d,fd,ed⟩ := ff
    obtain ⟨g,fg,eg⟩ := pl
    have id' : InjOn d (range rim) := by
      rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ p
      have eq : q (f (edge (square s))) = q (f (edge (square t))) :=
        (ed (edge (square s))).symm.trans (p.trans (ed (edge (square t))))
      exact congrArg (fun x : Box => x.val) (ef.injective (inj eq))
    have small : S ⊆ slab := by
      rintro _ ⟨s,rfl⟩
      exact box_val_mem (edge (bottom s))
    apply rim_inverse_form_on fd id' (fg.mono small)
    · rintro _ ⟨s,rfl⟩
      rw [ke]
      exact rim_val_mem _
    rintro _ ⟨s,rfl⟩
    rw [ke]
    exact (ed (edge (e (bottom s)))).trans ((congrArg q (hit s)).trans (eg s).symm)
  have both := outer_form k ke
  have merged := bottom_form.join both
  obtain ⟨K,rep,p⟩ := form (merged.mono (by rw [union_sdiff_self]; exact subset_union_right))
  exact ff.reparametrize rep p

end
end WeakSakuma.Terminal
end
end

/-! ## PLGlue -/
section

/-!
# Pasting piecewise linear faces along an arc

Place each copy on a half of the same square, identifying their
bottom edges. The two inverse coordinate maps agree after folding
the second coordinate with an absolute value. Thus the pasted map
still selects from finitely many affine formulas.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Tame.Poly Set Topology Function HalfSquare Metric
noncomputable section

private def unfoldHalf (x : Plane) : Plane := (x.1,2 * |x.2| - 1)

private theorem unfoldHalf_eq (b : Bool) (x : Box) : unfoldHalf (half b x).val = x.val := by
  obtain ⟨l,_⟩ := abs_le.mp (bounds.mp x.property).2
  have hn : 0 ≤ (1 + x.val.2) / 2 := by linarith
  have sg : |HalfSquare.sign b| = 1 := by cases b <;> simp [HalfSquare.sign]
  apply Prod.ext
  · rfl
  change 2 * |HalfSquare.sign b * ((1 + x.val.2) / 2)| - 1 = x.val.2
  rw [abs_mul,sg,one_mul,abs_of_nonneg hn]
  ring

private theorem unfoldHalf_slab : MapsTo unfoldHalf slab slab := by
  intro x hx
  have m : x ∈ closedBall (0 : Plane) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact hx
  obtain ⟨b,p,hp⟩ := half_cover ⟨x,m⟩
  have eq := unfoldHalf_eq b p
  rw [hp] at eq
  change ‖unfoldHalf x‖ ≤ 1
  rw [show unfoldHalf x = p.val from eq]
  simpa only [mem_closedBall,dist_zero_right] using p.property

theorem BoxForm.paste {u v f : Box → R3} (bu : BoxForm u) (bv : BoxForm v)
    (lo : ∀ p, f (half true p) = u p) (hi : ∀ p, f (half false p) = v p) :
    BoxForm f := by
  classical
  obtain ⟨a,fa,ea⟩ := bu
  obtain ⟨b,fb,eb⟩ := bv
  have p := Writes.ident slab id
  have fold : Form slab unfoldHalf :=
    p.fst.prod ((p.snd.abs.mul 2).sub (Writes.const _ id 1))
  let d (x : Plane) := if h : x ∈ closedBall (0 : Plane) 1 then f ⟨x,h⟩ else 0
  have eq (x : Box) : d x.val = f x := dif_pos x.property
  have cases' (x : Plane) (hx : x ∈ slab) :
      d x = (a ∘ unfoldHalf) x ∨ d x = (b ∘ unfoldHalf) x := by
    have m : x ∈ closedBall (0 : Plane) 1 := by
      rw [mem_closedBall,dist_zero_right]
      exact hx
    change d (⟨x,m⟩ : Box).val = (a ∘ unfoldHalf) (⟨x,m⟩ : Box).val ∨
      d (⟨x,m⟩ : Box).val = (b ∘ unfoldHalf) (⟨x,m⟩ : Box).val
    obtain ⟨j,p,hp⟩ := half_cover ⟨x,m⟩
    rw [← hp,eq,comp_apply,comp_apply,unfoldHalf_eq]
    cases j
    · exact .inr ((hi p).trans (eb p).symm)
    exact .inl ((lo p).trans (ea p).symm)
  exact ⟨d,(fa.comp fold unfoldHalf_slab).either (fb.comp fold unfoldHalf_slab) cases',eq⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] {q : X → R3}
    {U B V D R : Set X}

omit [TopologicalSpace X] [T2Space X] in
private theorem rim_image {f : Box → X} :
    range (f ∘ edge) = f '' {p : Box | ‖p.val‖ = 1} := by
  rw [range_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨r,rfl⟩
    simpa only [mem_sphere,dist_zero_right,mem_setOf,edge] using r.property
  exact fun h => ⟨⟨p.val,by rw [mem_sphere,dist_zero_right]; exact h⟩,rfl⟩

theorem PLFace.glue_arc (h : PLFace q U B) (k : PLFace q V D)
    (inj : Injective q ∨ q = 0) (d : ArcData U B V D R) (pl : SideForm (q ∘ d.arc)) :
    PLFace q (U ∪ V) R := by
  obtain ⟨u,eu,ru,bu,pu,au⟩ := PLFace.align h inj d.emb
    (fun _ m => (d.shared m).1) pl
  obtain ⟨v,ev,rv,bv,pv,av⟩ := PLFace.align k inj d.emb
    (fun _ m => (d.shared m).2) pl
  have seam (x) : u (edge (bottom x)) = v (edge (bottom x)) := (au x).trans (av x).symm
  have cross (p r) (e : u p = v r) : ∃ x, p = edge (bottom x) ∧ r = edge (bottom x) := by
    have mem : u p ∈ U ∩ V := ⟨ru ▸ mem_range_self p,by rw [e,← rv]; exact mem_range_self r⟩
    rw [d.meet] at mem
    obtain ⟨x,hx⟩ := mem
    exact ⟨x,eu.injective ((au x).trans hx).symm,
      ev.injective (e.symm.trans ((av x).trans hx).symm)⟩
  obtain ⟨f,ef,lo,hi⟩ := HalfSquare.paste u v eu.continuous ev.continuous eu.injective
    ev.injective seam cross
  refine ⟨f,ef,?_,?_,pu.paste pv (fun p => congrArg q (lo p)) (fun p => congrArg q (hi p))⟩
  · rw [← ru,← rv]
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨b,w,rfl⟩ := half_cover p
      cases b
      · exact .inr ⟨w,(hi w).symm⟩
      exact .inl ⟨w,(lo w).symm⟩
    rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact ⟨_,lo p⟩
    exact ⟨_,hi p⟩
  have result : R = (u ∘ edge) '' outer ∪ (v ∘ edge) '' outer := by
    rw [outer_image (eu.isEmbedding.comp edge_emb),outer_image (ev.isEmbedding.comp edge_emb),bu,bv,
      show (u ∘ edge) ∘ bottom = d.arc from funext au,
      show (v ∘ edge) ∘ bottom = d.arc from funext av]
    exact d.result.trans union_diff_distrib
  rw [rim_image,result]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨b,w,rfl⟩ := half_cover p
    obtain ⟨r,hr,rfl⟩ := (on_outer b w).mp hp
    cases b
    · exact .inr ⟨r,hr,(hi _).symm⟩
    exact .inl ⟨r,hr,(lo _).symm⟩
  rintro (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)
  · exact ⟨_,(on_outer true _).mpr ⟨r,hr,rfl⟩,lo _⟩
  exact ⟨_,(on_outer false _).mpr ⟨r,hr,rfl⟩,hi _⟩

end
end WeakSakuma.Terminal
end
end

/-! ## PLRecognize -/
section

/-!
# Piecewise linear recognition by splitting sets of triangles

Every cut in the piece induction has a seam on a single chart.
The projected parametrization of that chart supplies the side
formulas needed to glue two smaller piecewise linear disks.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Tame.Poly Set Function Topology Simplicial
open scoped Classical
noncomputable section

/- The nerve and the triangle charts may live in different spaces, as at a vertex link. -/
variable {V X Y : Type} [TopologicalSpace X] [T2Space X] {U : V → Set Y}
    (S : Numbered U) (mark : X → Set V)

theorem pl_recognize (q : X → R3) (inj : Injective q ∨ q = 0)
    (charts : ∀ t, ∀ {a b c}, a ≠ b → a ≠ c → b ≠ c → (S.T t).val = {a,b,c} →
      ∃ ch : Chart mark a b c, SimplexForm (q ∘ ch.f))
    {A : Finset (Fin S.sk.f)} (con : S.sk.dualConnected A) (fr : S.sk.free A)
    (thin : S.sk.thin A) (exactness : S.sk.ExactOn A (S.sk.usedEdges A)) :
    PLFace q (mark ⁻¹' S.cells A) (mark ⁻¹' S.border A) := by
  let good (L : Finset (Fin S.sk.f)) := S.regular L ∧
    PLFace q (mark ⁻¹' S.cells L) (mark ⁻¹' S.border L)
  suffices good A from this.2
  refine S.sk.piece_induct S.nerve S.tri S.dis
    (fun {_} => S.sk.split_piece_of_free) good ?_ ?_ con fr thin exactness
  · intro t
    obtain ⟨reg,a,b,c,ab,ac,bc,eq,face,rim⟩ := S.cell_single t
    obtain ⟨ch,p⟩ := charts t ab ac bc eq
    refine ⟨reg,?_⟩
    rw [face,rim]
    exact ch.pl_face p
  · rintro L R dis th ⟨t,_,ne,sub,small⟩ verts ⟨rL,hL⟩ ⟨rR,hR⟩
    obtain ⟨reg,shared,res⟩ := S.cell_join dis th verts rL rR
    obtain ⟨legs,a,b,c,ab,ac,bc,eq,seam,tips⟩ := S.cell_seam _ t ne sub small
    obtain ⟨ch,p⟩ := charts t ab ac bc eq
    have j : Chart.Join legs a b c (S.cells L) (S.border L) (S.cells R) (S.border R)
        (S.border (L ∪ R)) := by
      exact ⟨(S.cells_inter dis verts).trans seam,by rwa [← seam],by rwa [← seam,← tips]⟩
    refine ⟨reg,?_⟩
    rw [S.cells_union,preimage_union]
    exact hL.glue_arc hR inj (ch.arcData j) (p.path legs)

end
end WeakSakuma.Terminal.Numbered
end
end

/-! ## SheetCoordinates -/
section

/-!
# Coordinates separating the sheets of a locally injective disk

At a center z choose an open patch with closure in one injectivity
neighborhood. A tent over the projected point f z vanishes on the
patch boundary. Extend it by zero outside the patch. Finitely many
positive sets of these tents cover the disk. Their values distinguish
points in the same fiber and use only finitely many affine formulas
in the original three coordinates.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Metric
open scoped Classical
noncomputable section

namespace SheetCoordinates

private theorem choices :
    ∃ S : Set (R3 →ₗ[ℝ] ℝ), S.Finite ∧ ∀ x, ∃ i ∈ S, ‖x‖ = i x := by
  let a : R3 →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
  let b : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
  let c : R3 →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)
  let S := ({a,b,c} : Set (R3 →ₗ[ℝ] ℝ))
  have fin : S.Finite := by simp [S]
  refine ⟨S ∪ (fun i => -i) '' S, fin.union (fin.image _), ?_⟩
  intro x
  have aux : ∃ j ∈ S, ‖x‖ = |j x| := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    rcases max_choice |x.1| (max |x.2.1| |x.2.2|) with e|e
    · exact ⟨a,by simp [S],e⟩
    rcases max_choice |x.2.1| |x.2.2| with h|h
    · exact ⟨b,by simp [S],e.trans h⟩
    · exact ⟨c,by simp [S],e.trans h⟩
  obtain ⟨j,hj,e⟩ := aux
  rcases abs_choice (j x) with h|h
  · exact ⟨j,.inl hj,e.trans h⟩
  exact ⟨-j,.inr ⟨j,hj,rfl⟩,e.trans h⟩

private theorem tent {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f)
    (z : StandardDisk) :
    ∃ (p : StandardDisk → ℝ) (S : Set (R3 →ᵃ[ℝ] ℝ)), Continuous p ∧
      0 < p z ∧ InjOn f {x | 0 < p x} ∧ S.Finite ∧ ∀ x, ∃ a ∈ S, p x = a (f x) := by
  obtain ⟨U,ou,hz,inj⟩ := loc z
  obtain ⟨V,ov,sub,inside,_⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton ou (singleton_subset_iff.mpr hz)
  have hzv : z ∈ V := sub rfl
  have out : f z ∉ f '' frontier V := by
    rintro ⟨x,hx,eq⟩
    have e := inj (inside (frontier_subset_closure hx)) hz eq
    exact hx.2 (ov.interior_eq.symm ▸ e.symm ▸ hzv)
  have closed := ((isClosed_frontier (s := V)).isCompact.image cf).isClosed
  obtain ⟨r,pos,dis⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds out)
  let w (x : StandardDisk) := max 0 (r - ‖f x - f z‖)
  let p := V.piecewise w (fun _ => 0)
  have cp : Continuous p := by
    apply continuous_piecewise _ (show Continuous w by unfold w; fun_prop).continuousOn
      continuous_const.continuousOn
    intro x hx
    have le : r ≤ ‖f x - f z‖ := le_of_not_gt fun lt =>
      dis (show f x ∈ ball (f z) r by rwa [mem_ball,dist_eq_norm]) (mem_image_of_mem f hx)
    exact max_eq_left (sub_nonpos.mpr le)
  have zero {x : StandardDisk} (h : x ∉ V) : p x = 0 := piecewise_eq_of_notMem _ _ _ h
  obtain ⟨A,fa,abs⟩ := choices
  let L (j : R3 →ₗ[ℝ] ℝ) : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 (r + j (f z)) - j.toAffineMap
  refine ⟨p,insert 0 (L '' A),cp,?_,?_,(fa.image L).insert _,?_⟩
  · simp [p,hzv,w,pos]
  · apply inj.mono
    intro x hx
    apply inside
    apply subset_closure
    exact by_contra fun h => (show 0 < p x from hx).ne' (zero h)
  intro x
  have u : p x = 0 ∨ p x = r - ‖f x - f z‖ := by
    by_cases hx : x ∈ V
    · rw [show p x = w x from piecewise_eq_of_mem _ _ _ hx]
      exact max_choice _ _
    exact Or.inl (zero hx)
  rcases u with h|h
  · exact ⟨0,Or.inl rfl,h⟩
  obtain ⟨j,hj,e⟩ := abs (f x - f z)
  refine ⟨L j,Or.inr (mem_image_of_mem L hj),?_⟩
  rw [h,e,map_sub]
  change r - (j (f x) - j (f z)) = r + j (f z) - j (f x)
  ring

end SheetCoordinates

theorem sheet_coordinates {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f) :
    ∃ (J : Type) (_ : Fintype J) (g : StandardDisk → J → ℝ),
      IsEmbedding (fun x => (f x,g x)) ∧
      ∃ A : Set (R3 →ᵃ[ℝ] (J → ℝ)), A.Finite ∧ ∀ x, ∃ a ∈ A, g x = a (f x) := by
  choose p S cp pos inj fin select using SheetCoordinates.tent cf loc
  let V (z) := {x | 0 < p z x}
  have op (z) : IsOpen (V z) := isOpen_lt continuous_const (cp z)
  obtain ⟨B,sub⟩ := isCompact_univ.elim_finite_subcover V op
    (fun z _ => mem_iUnion.mpr ⟨z,pos z⟩)
  let g (x : StandardDisk) (j : ↥B) := p j.val x
  have cg : Continuous g := continuous_pi fun j => cp j.val
  let A := {a : ↥B → (R3 →ᵃ[ℝ] ℝ) | ∀ j, a j ∈ S j.val}
  have fa : A.Finite := Set.Finite.pi' (fun j : ↥B => fin j.val)
  let pack (a : ↥B → (R3 →ᵃ[ℝ] ℝ)) : R3 →ᵃ[ℝ] (↥B → ℝ) := AffineMap.pi a
  refine ⟨↥B,inferInstance,g,?_,pack '' A,fa.image _,?_⟩
  · apply ((cf.prodMk cg).isClosedEmbedding ?_).isEmbedding
    intro x y eq
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (sub (mem_univ x))
    have e : p j x = p j y := congrFun (congrArg Prod.snd eq) ⟨j,hj⟩
    exact inj j hx (show 0 < p j y from e ▸ (show 0 < p j x from hx)) (congrArg Prod.fst eq)
  intro x
  choose a ha e using fun j : ↥B => select j.val x
  exact ⟨pack a,mem_image_of_mem pack (show a ∈ A from ha),funext e⟩

end
end WeakSakuma
end
end

/-! ## SheetLift -/
section

/-!
# Lifting the flat covers of a projected disk and its boundary

Every graph formula maps each affine subspace into another of at most
the same dimension. The same extra coordinates work on the disk and
on its prescribed boundary.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

theorem FlatCover.with_graph {X J : Type} [Fintype J] {n : ℕ} {f : X → R3}
    {g : X → J → ℝ} {A : Set (R3 →ᵃ[ℝ] (J → ℝ))} (h : FlatCover (range f) n)
    (fin : A.Finite) (sel : ∀ x, ∃ a ∈ A, g x = a (f x)) :
    FlatCover (range (fun x => (f x,g x))) n := by
  have w : Tame.Poly.Writes univ f g := ⟨A,fin,fun x _ => sel x⟩
  rw [← image_univ] at h ⊢
  exact h.select_affine ((Tame.Poly.Writes.ident univ f).prod w)

theorem lift_flat {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f)
    (planes : FlatCover (range f) 2) (lines : FlatCover (range (f ∘ diskBoundary)) 1) :
    ∃ (J : Type) (_ : Fintype J) (g : StandardDisk → J → ℝ),
      IsEmbedding (fun x => (f x,g x)) ∧ FlatCover (range (fun x => (f x,g x))) 2 ∧
      FlatCover (range ((fun x => (f x,g x)) ∘ diskBoundary)) 1 := by
  obtain ⟨J,inst,g,emb,A,fin,sel⟩ := sheet_coordinates cf loc
  exact ⟨J,inst,g,emb,planes.with_graph fin sel,
    lines.with_graph (g := g ∘ diskBoundary) fin (fun s => sel (diskBoundary s))⟩

end
end WeakSakuma
end
end

/-! ## FlatTests -/
section

/-!
# Cutting a finite family of affine flats into sign cells

Quotient coordinates detect membership of a flat.
-/
@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem one_flat (a : AffineSubspace ℝ E) :
    ∃ (J : Type) (_ : Fintype J) (t : J → AffineTest E),
      ∀ x, x ∈ a ↔ ∀ j, (t j).eval x = 0 := by
  by_cases h : ∃ x, x ∈ a
  · obtain ⟨y,hy⟩ := h
    let b := Module.finBasis ℝ (E ⧸ a.direction)
    let q := a.direction.mkQ
    refine ⟨Fin (Module.finrank ℝ (E ⧸ a.direction)),inferInstance,
      fun i => ⟨(b.coord i).comp q,b.coord i (q y)⟩,?_⟩
    intro x
    have eq : x ∈ a ↔ q x = q y := by
      rw [show q x = q y ↔ x-y ∈ a.direction from Submodule.Quotient.eq a.direction]
      simpa using AffineSubspace.vadd_mem_iff_mem_direction (x-y) hy
    rw [eq]
    constructor
    · intro e i
      exact sub_eq_zero.mpr (congrArg (b.coord i) e)
    · intro e
      exact b.ext_elem fun i => sub_eq_zero.mp (e i)
  refine ⟨Unit,inferInstance,fun _ => ⟨0,1⟩,fun x => ⟨fun hx => (h ⟨x,hx⟩).elim,?_⟩⟩
  intro e
  have bad : (0:ℝ) - 1 = 0 := e ()
  norm_num at bad

theorem flat_tests {P L : Set (AffineSubspace ℝ E)} (p : P.Finite) (l : L.Finite) :
    ∃ (J : Type) (_ : Fintype J) (test : J → AffineTest E),
      ∀ a ∈ P ∪ L, ∃ S : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ S, (test j).eval x = 0 := by
  letI := (p.union l).fintype
  choose I inst t eq using fun a : ↥(P ∪ L) => one_flat a.val
  letI : ∀ a, Fintype (I a) := inst
  refine ⟨Σ a, I a,inferInstance,fun j => t j.1 j.2,?_⟩
  intro a ha
  let b : ↥(P ∪ L) := ⟨a,ha⟩
  refine ⟨range (fun j => (⟨b,j⟩ : Σ c, I c)),?_⟩
  intro x
  rw [show x ∈ a ↔ _ from eq b x]
  constructor
  · rintro h _ ⟨i,rfl⟩
    exact h i
  exact fun h i => h _ (mem_range_self i)

end
end WeakSakuma
end
end

/-! ## PlaneChart -/
section

/-!
# A patch of an embedded disk in an affine plane

A subspace of dimension at most two admits a linear injection into the
coordinate plane. Apply planar openness to this projection on a disk
patch. Its image contains a neighborhood, forcing dimension two.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter Module
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : StandardDisk → E} {p : AffineSubspace ℝ E}

private theorem plane_projection (hp : finrank ℝ p.direction ≤ 2) :
    ∃ g : E →ₗ[ℝ] (ℝ × ℝ), InjOn g p := by
  have le : finrank ℝ p.direction ≤ finrank ℝ (ℝ × ℝ) := by simpa [finrank_prod] using hp
  obtain ⟨f,inj⟩ := finrank_le_iff_exists_linearMap.mp le
  obtain ⟨g,he⟩ := f.exists_extend
  refine ⟨g,fun x hx y hy h => ?_⟩
  let v : p.direction := ⟨x - y,AffineSubspace.vsub_mem_direction hx hy⟩
  have z : f v = f 0 := by
    rw [← he,map_zero]
    change g (x-y) = 0
    rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val (inj z))

theorem disk_in_plane (ed : IsEmbedding d) {z : StandardDisk} (hz : ‖z.val‖ < 1)
    (hp : finrank ℝ p.direction ≤ 2) (localP : ∀ᶠ w in 𝓝 z, d w ∈ p) :
    2 ≤ finrank ℝ p.direction ∧ range d ∈ 𝓝[(p : Set E)] (d z) := by
  obtain ⟨g,ig⟩ := plane_projection hp
  let U := d ⁻¹' (p : Set E)
  have u : U ∈ 𝓝 z := localP
  have mem : d z ∈ p := (show z ∈ U from mem_of_mem_nhds u)
  have cg := g.continuous_of_finiteDimensional
  have op := plane_image u hz (cg.comp ed.continuous)
    (fun a ha b hb e => ed.injective (ig ha hb e))
  constructor
  · have whole : p.map g.toAffineMap = ⊤ := by
      apply top_unique
      rw [← isOpen_interior.affineSpan_eq_top ⟨_,mem_interior_iff_mem_nhds.mpr op⟩]
      apply affineSpan_le.mpr
      intro x hx
      obtain ⟨w,hw,rfl⟩ := interior_subset hx
      exact AffineSubspace.mem_map.mpr ⟨d w,hw,rfl⟩
    have dim : finrank ℝ (p.map g.toAffineMap).direction ≤ finrank ℝ p.direction := by
      rw [AffineSubspace.map_direction]
      exact Submodule.finrank_map_le _ _
    rw [whole,AffineSubspace.direction_top,finrank_top] at dim
    simpa [finrank_prod] using dim
  · refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨g ⁻¹' ((g ∘ d) '' U),cg.continuousAt.preimage_mem_nhds op,?_⟩
    rintro x ⟨⟨w,hw,e⟩,hx⟩
    exact ⟨w,ig hw hx e⟩

end
end WeakSakuma
end
end

/-! ## RegularDisk -/
section

/-!
# The regular points of a disk in finitely many planes

Avoid the frontiers of the preimages of the given affine subspaces.
At each remaining interior point, every subspace containing the point
contains an entire disk patch. No line can contain such a patch, and
two planes containing one must coincide. At every regular point the
disk fills a relative neighborhood in its unique supporting plane.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter Module
noncomputable section

private theorem disk_inside_dense :
    Dense {z : StandardDisk | ‖z.val‖ < 1} := by
  intro z
  have im : Subtype.val '' {z : StandardDisk | ‖z.val‖ < 1} = Metric.ball (0 : ℂ) 1 := by
    have h := image_preimage_eq_of_subset (f := (Subtype.val : StandardDisk → ℂ))
      (show Metric.ball (0:ℂ) 1 ⊆ range _ by rw [Subtype.range_val]; exact Metric.ball_subset_closedBall)
    simpa only [Metric.ball,dist_zero_right,preimage_ofPred_eq] using h
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,im,closure_ball _ one_ne_zero]
  exact z.property

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : StandardDisk → E} {P L : Set (AffineSubspace ℝ E)}

private theorem planes_equal {p q : AffineSubspace ℝ E} (ed : IsEmbedding d)
    {z : StandardDisk} (hz : ‖z.val‖ < 1)
    (dp : finrank ℝ p.direction ≤ 2) (dq : finrank ℝ q.direction ≤ 2)
    (lp : ∀ᶠ w in 𝓝 z, d w ∈ p) (lq : ∀ᶠ w in 𝓝 z, d w ∈ q) : p = q := by
  have ip := AffineSubspace.direction_le (show p ⊓ q ≤ p from inf_le_left)
  have iq := AffineSubspace.direction_le (show p ⊓ q ≤ q from inf_le_right)
  have rank := (disk_in_plane (p := p ⊓ q) ed hz
    ((Submodule.finrank_mono ip).trans dp) (lp.and lq)).1
  have eq : p.direction = q.direction :=
    (Submodule.eq_of_le_of_finrank_le ip (dp.trans rank)).symm.trans
      (Submodule.eq_of_le_of_finrank_le iq (dq.trans rank))
  exact AffineSubspace.ext_of_direction_eq eq ⟨d z,lp.self_of_nhds,lq.self_of_nhds⟩

private theorem plane_regular_dense (ed : IsEmbedding d)
    (fp : P.Finite) (fl : L.Finite)
    (dp : ∀ p ∈ P, finrank ℝ p.direction ≤ 2)
    (dl : ∀ l ∈ L, finrank ℝ l.direction ≤ 1)
    (cp : ∀ x ∈ range d, ∃ p ∈ P, x ∈ p) :
    range d ⊆ closure {x ∈ range d | ∃ p, PlaneRegular P L x p} := by
  let : Finite ↥(P ∪ L) := (fp.union fl).to_subtype
  let A (r : AffineSubspace ℝ E) := d ⁻¹' (r : Set E)
  let U := {z : StandardDisk | ‖z.val‖ < 1}
  let D := {z : StandardDisk | ∀ r : ↥(P ∪ L), z ∈ A r.val → A r.val ∈ 𝓝 z}
  have de : Dense D := dense_stable (T := fun r : ↥(P ∪ L) => A r.val)
    (fun r => r.val.isClosed_of_finiteDimensional.preimage ed.continuous)
  have dense := disk_inside_dense.inter_of_isOpen_left de
    (isOpen_lt continuous_subtype_val.norm continuous_const)
  refine Subset.trans ?_ (Subset.trans (image_closure_subset_closure_image
    (s := U ∩ D) ed.continuous) (closure_mono ?_))
  · rintro _ ⟨z,rfl⟩
    exact ⟨z,dense z,rfl⟩
  rintro _ ⟨z,⟨hz,hgood⟩,rfl⟩
  have localP (p : AffineSubspace ℝ E) (hp : p ∈ P ∪ L) (m : d z ∈ p) :
      ∀ᶠ w in 𝓝 z, d w ∈ p := hgood ⟨p,hp⟩ m
  obtain ⟨p,hp,m⟩ := cp (d z) (mem_range_self z)
  refine ⟨mem_range_self z,p,hp,m,?_,?_⟩
  · exact fun q hq k => planes_equal ed hz (dp q hq) (dp p hp)
      (localP q (.inl hq) k) (localP p (.inl hp) m)
  intro l hl k
  have d1 := dl l hl
  have d2 := (disk_in_plane ed hz (d1.trans (by norm_num)) (localP l (.inr hl) k)).1
  omega

theorem disk_regular (ed : IsEmbedding d)
    (fp : P.Finite) (fl : L.Finite)
    (dp : ∀ p ∈ P, finrank ℝ p.direction ≤ 2)
    (dl : ∀ l ∈ L, finrank ℝ l.direction ≤ 1)
    (cp : ∀ x ∈ range d, ∃ p ∈ P, x ∈ p)
    (cl : ∀ x ∈ range (d ∘ diskBoundary), ∃ l ∈ L, x ∈ l) :
    range d ⊆ closure {x ∈ range d | ∃ p, PlaneRegular P L x p} ∧
      ∀ x ∈ range d, ∀ p, PlaneRegular P L x p → range d ∈ 𝓝[(p : Set E)] x := by
  refine ⟨plane_regular_dense ed fp fl dp dl cp,?_⟩
  rintro _ ⟨z,rfl⟩ p ⟨hp,_,onlyP,off⟩
  rcases disk_cases z with ⟨s,rfl⟩ | hz
  · obtain ⟨l,hl,m⟩ := cl _ (mem_range_self s)
    exact (off l hl m).elim
  have unique : ∀ᶠ w in 𝓝 z, ∀ q ∈ P, d w ∈ q → q = p := by
    apply (eventually_all_finite fp).mpr
    intro q hq
    by_cases h : q = p
    · exact Eventually.of_forall (fun _ _ => h)
    have n : d z ∈ (q : Set E)ᶜ := fun m => h (onlyP q hq m)
    have near : ∀ᶠ w in 𝓝 z, d w ∉ q :=
      ed.continuous.continuousAt (q.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds n)
    exact near.mono fun _ nw hw => (nw hw).elim
  refine (disk_in_plane ed hz (dp p hp) ?_).2
  filter_upwards [unique] with w hw
  obtain ⟨q,hq,m⟩ := cp _ (mem_range_self w)
  exact (hw q hq m) ▸ m

end
end WeakSakuma
end
end

/-! ## FlatDisk -/
section

/-!
# Triangulating locally injective disks with a finite plane cover

Separate sheets by finitely many affine graph coordinates. The graph
image is a compact union of sign faces, and a chain of sign faces in
any one of its planes has at most three terms. The first projection
takes this triangulation to the given disk map in three-space.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function
noncomputable section

theorem disk_cells {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : StandardDisk → E} (ed : IsEmbedding d)
    (pl : FlatCover (range d) 2) (bd : FlatCover (range (d ∘ diskBoundary)) 1) :
    ∃ (I : Type) (_ : Fintype I) (A : FiniteCells E I), A.region = range d := by
  obtain ⟨P,fp,dp,cp⟩ := pl
  obtain ⟨L,fl,dl,cl⟩ := bd
  obtain ⟨dense,op⟩ := disk_regular ed fp fl dp dl cp cl
  obtain ⟨I,inst,test,tests⟩ := flat_tests fp fl
  have cm := isCompact_range ed.continuous
  exact ⟨I,inst,⟨test,range d,cm,saturated_of_regular cm.isClosed dense op tests⟩,rfl⟩

/-- A continuous locally injective disk lying in finitely many planes,
with boundary in finitely many lines, admits a triangulation on which
the original map is affine face by face. -/
theorem flat_disk {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f)
    (planes : FlatCover (range f) 2) (lines : FlatCover (range (f ∘ diskBoundary)) 1) :
    Nonempty (TriangleMap f) := by
  obtain ⟨J,inst,g,ed,pl,bd⟩ := lift_flat cf loc planes lines
  obtain ⟨I,_,A,reg⟩ := disk_cells ed pl bd
  obtain ⟨e,eq⟩ := A.parametrization ed reg
  refine ⟨⟨A.V,A.K,A.flat_dim (k := 2) (reg.symm ▸ pl),e.symm,fun i => (A.center i).1,?_⟩⟩
  intro x
  have h := congrArg (LinearMap.fst ℝ R3 (J → ℝ)) (eq (e.symm x))
  rw [e.apply_symm_apply,FiniteCells.point,map_sum] at h
  simp only [map_smul] at h
  exact h

end
end WeakSakuma.Position
end
end

/-! ## FlatTools -/
section
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set E} {n : ℕ}

theorem FlatCover.of_form {U : Set (ℝ × ℝ)} {g : ℝ × ℝ → E} (h : Tame.Poly.Form U g) :
    FlatCover (g '' U) 2 := by
  obtain ⟨A,fin,pieces⟩ := h
  refine ⟨(fun a => AffineSubspace.map a ⊤) '' A,fin.image _,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    rw [AffineSubspace.map_direction,AffineSubspace.direction_top,Submodule.map_top]
    simpa [Module.finrank_prod] using a.linear.finrank_range_le
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,e⟩ := pieces x hx
  exact ⟨_,mem_image_of_mem _ ha,x,by simp,e.symm⟩

theorem FlatCover.mono (h : FlatCover S n) (s : T ⊆ S) : FlatCover T n := by
  obtain ⟨A,f,b,c⟩ := h
  exact ⟨A,f,b,fun x hx => c x (s hx)⟩

theorem FlatCover.union (h : FlatCover S n) (g : FlatCover T n) : FlatCover (S ∪ T) n := by
  obtain ⟨A,f,b,c⟩ := h
  obtain ⟨B,e,d,k⟩ := g
  refine ⟨A ∪ B,f.union e,fun a ha => ha.elim (b a) (d a),?_⟩
  intro x hx
  rcases hx with hx|hx
  · obtain ⟨a,m,p⟩ := c x hx
    exact ⟨a,.inl m,p⟩
  obtain ⟨a,m,p⟩ := k x hx
  exact ⟨a,.inr m,p⟩

theorem flatCover_iUnion {ι : Type} [Finite ι] {s : ι → Set E}
    (h : ∀ i, FlatCover (s i) n) : FlatCover (⋃ i, s i) n := by
  unfold FlatCover at h
  choose A f b c using h
  refine ⟨⋃ i, A i,finite_iUnion f,?_,?_⟩
  · intro a ha
    obtain ⟨i,m⟩ := mem_iUnion.mp ha
    exact b i a m
  intro x hx
  obtain ⟨i,m⟩ := mem_iUnion.mp hx
  obtain ⟨a,r,p⟩ := c i x m
  exact ⟨a,mem_iUnion.mpr ⟨i,r⟩,p⟩

end
end WeakSakuma
end
end

/-! ## FlatTriangles -/
section

/-!
# The planes and lines containing finite triangular images

A convex hull on at most n+1 points is contained
in an affine subspace of dimension at most n. Empty hulls may be omitted.
-/
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section

/-- Bound the images of all simplices with at most k vertices at once. -/
theorem affine_hulls {V : Type} [Fintype V] {K : Tower.Complex V} (v : V → R3) (k : ℕ) :
    ∃ S, FiniteHulls S k ∧ ∀ z : ↥K.points, ({i | z.val i ≠ 0} : Set V).ncard ≤ k →
      Position.affine v z ∈ S := by
  classical
  let A := {s : Set V | s.ncard ≤ k}
  refine ⟨⋃ s ∈ A, convexHull ℝ (v '' s),finite_hulls (s := fun s => v '' s) (toFinite A)
    (fun s hs => ⟨toFinite _,(ncard_image_le (toFinite _)).trans hs⟩) rfl,?_⟩
  intro z dim
  let s : Set V := {i | z.val i ≠ 0}
  refine mem_iUnion₂.mpr ⟨s,dim,?_⟩
  have van i (_ : i ∈ Finset.univ) (hi : i ∉ s.toFinset) : z.val i = 0 :=
    by simpa [s] using hi
  rw [Position.affine, ← Finset.sum_subset (Finset.subset_univ s.toFinset)
    (fun i a b => by rw [van i a b,zero_smul])]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => K.nonneg _ z.property i)
    ((Finset.sum_subset (Finset.subset_univ _) van).trans (K.total _ z.property))
    (fun i hi => subset_convexHull ℝ _ (mem_image_of_mem _ (mem_toFinset.mp hi)))

/-- Only the size of the supports visited by the parametrization matters. -/
theorem affine_planes {V X : Type} [Fintype V] {K : Tower.Complex V}
    (v : V → R3) (c : X → ↥K.points) {f : X → R3}
    (lin : ∀ z, f z = Position.affine v (c z))
    (dim : ∀ z, ({i | (c z).val i ≠ 0} : Set V).ncard ≤ 3) : FlatCover (range f) 2 := by
  obtain ⟨S,h,inc⟩ := affine_hulls (K := K) v 3
  apply h.flat_cover.mono
  rintro _ ⟨z,rfl⟩
  rw [lin]
  exact inc _ (dim z)

end
end WeakSakuma
end
end

/-! ## DiskMarked -/
section

/-!
# Marking a polygonal cycle in the image of an embedded disk in a finite union of planes

Include tests for the individual segments of the cycle when triangulating the
image. The resulting barycentric charts are affine in the target coordinates.
-/
@[expose] public section
namespace WeakSakuma
open Tame.Poly Set Topology Function Radial Terminal
noncomputable section

theorem disk_marked {γ : T → StandardDisk} {f : StandardDisk → R3} (cf : IsEmbedding f)
    (pl : FlatCover (range f) 2) (bd : FlatCover (range (f ∘ diskBoundary)) 1)
    (lines : FiniteHulls (range (f ∘ γ)) 2) :
    ∃ (D : FlatLoop γ) (v : D.V → R3),
      ∀ x : ↥D.K.points, f (D.e x) = ∑ i, x.val i • v i := by
  obtain ⟨I,_,B,r⟩ := Position.disk_cells cf pl bd
  obtain ⟨J,_,A,reg,mark,_⟩ := B.mark_hulls lines
  rw [range_comp] at lines mark
  obtain ⟨e,eq,curve,dim⟩ := A.marked_curve cf (reg.trans r) lines mark
  exact ⟨⟨A.V,A.K,e,A.vertex_used,curve,dim⟩,A.center,eq⟩

theorem Tower.Complex.chart_form {V X : Type} [Fintype V] [TopologicalSpace X]
    (K : Tower.Complex V) (e : ↥K.points ≃ₜ X) {f : X → R3} {v : V → R3}
    (lin : ∀ x : ↥K.points, f (e x) = ∑ i, x.val i • v i)
    [DecidableEq V] {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : X) (hx : ∀ i ∈ ({a,b,c} : Set V), 0 < (e.symm x).val i) :
    ∃ t : Simplicial.Chart (fun y => {i | 0 < (e.symm y).val i}) a b c,
      SimplexForm (f ∘ t.f) := by
  obtain ⟨t,coords⟩ := K.star_coordinates e ab ac bc x hx
  let d (z : Plane) : R3 := (1-(z.1+z.2)) • v a + z.1 • v b + z.2 • v c
  refine ⟨t,d,?_,?_⟩
  · have x := Writes.ident slab id
    exact ((((Writes.const _ id (1:ℝ)).sub (x.fst.add x.snd)).act (v a)).add
      (x.fst.act (v b))).add (x.snd.act (v c))
  intro w
  have eval : f (t.f w) = ∑ i, (e.symm (t.f w)).val i • v i := by
    simpa only [e.apply_symm_apply] using lin (e.symm (t.f w))
  change d w.val = f (t.f w)
  rw [eval,coords]
  simp [d,add_smul,Finset.sum_add_distrib,ite_smul]

end
end WeakSakuma
end
end

/-! ## FlatCap -/
section

/-!
# One cap construction for a marked circle

Apply the same recognition to the marked disk and to a terminal surface.
The affine formula is retained in the polygonal application. For an
ordinary cap, use the zero map and cone the prescribed boundary directly
to the square.
-/
@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

section
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)

theorem pl_piece [T2Space X] (N : Numbered D.star) (em : IsClosedEmbedding γ) {L : Finset (Fin N.sk.f)}
    (thin : N.sk.thin L)
    (ex : N.sk.ExactOn L (N.sk.usedEdges L ∪ D.curveEdges N.sk N.v))
    {q : X → R3} {w : D.V → R3} (inj : Injective q ∨ q = 0)
    (lin : ∀ x : ↥D.K.points, q (D.e x) = ∑ i, x.val i • w i) :
    ∃ A, PLFace q (D.mark ⁻¹' N.cells A) (range γ) := by
  have v := D.valence em
  have ne := D.curveEdges_nonempty N.sk N.v N.nerve v
  have degree := D.edge_degree N.sk N.v N.nerve v
  obtain ⟨A,_,rim,con,fr,th,exactOn⟩ :=
    N.sk.simple_cap N.tri N.dis N.nerve.distinct thin
      (D.curveEdges N.sk N.v) ne degree (fun _ => D.simple_cycle N.sk N.v N.nerve em) ex
  refine ⟨A,?_⟩
  rw [D.line_trace N em,← rim]
  apply N.pl_recognize D.mark q inj _ con fr th exactOn
  intro t a b c ab ac bc eq
  obtain ⟨x,hx⟩ := (N.T t).property.2
  exact D.K.chart_form D.e lin ab ac bc x (fun i hi => hx i (by simpa [eq] using hi))

open Terminal.HalfSquare in
theorem prescribe {U : Set X} (em : IsClosedEmbedding γ) (cap : PLFace 0 U (range γ)) :
    ∃ g : StandardDisk → X, IsClosedEmbedding g ∧ range g = U ∧ ∀ s, g (diskBoundary s) = γ s := by
  obtain ⟨f,ef,rf,bf,_⟩ := cap
  let h := (ef.isEmbedding.comp edge_emb).toHomeomorph
  let a := em.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr bf.symm)
  obtain ⟨e,b⟩ := radial_model (a.trans h.symm)
  refine ⟨f ∘ e,ef.comp e.isClosedEmbedding,(e.surjective.range_comp f).trans rf,fun s => ?_⟩
  have bd : e (diskBoundary s) = edge (h.symm (a s)) :=
    (b (s,0)).trans (Subtype.ext (by simp [radiusPoint,edge]))
  rw [comp_apply,bd]
  exact congrArg Subtype.val (h.apply_symm_apply (a s))

end

variable {γ : T → StandardDisk} (D : FlatLoop γ)

theorem disk_piece (N : Numbered D.star) (em : IsClosedEmbedding γ)
    {q : StandardDisk → R3} {w : D.V → R3} (inj : Injective q ∨ q = 0)
    (lin : ∀ x : ↥D.K.points, q (D.e x) = ∑ i, x.val i • w i) :
    ∃ A, PLFace q (D.mark ⁻¹' N.cells A) (range γ) :=
  D.pl_piece N em (D.thin N) (fun x hx => by
    obtain ⟨y,hy⟩ := D.exactness N x (fun t => hx t (Finset.mem_univ _))
    exact ⟨y,fun i _ => hy i⟩) inj lin

include D in
theorem cap (em : IsClosedEmbedding γ) :
    ∃ f : StandardDisk → StandardDisk, IsClosedEmbedding f ∧
      ∀ s, f (diskBoundary s) = γ s := by
  obtain ⟨N⟩ := numbered D.star D.star_nonempty
  obtain ⟨_,h⟩ := D.disk_piece N em (q := 0) (w := 0) (.inr rfl) (by simp)
  obtain ⟨f,ef,_,bd⟩ := prescribe em h
  exact ⟨f,ef,bd⟩

end
end WeakSakuma.FlatLoop
end
end

/-! ## FlatExist -/
section

/-!
# Marking a polygonal circle in a realization of the disk

Refine the source and the marked set together. The sign faces in the marked set
have dimension at most one because this set is covered by finitely many
segments.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Tower
noncomputable section
variable {γ : T → StandardDisk}

theorem flat_loop_of_hulls {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {k : ℕ}
    (e : StandardDisk ≃ₜ ↥M)
    (hull : FiniteHulls M k) (h : FiniteHulls (range fun s => (e (γ s)).val) 2) :
    Nonempty (FlatLoop γ) := by
  have compact : IsCompact M := isCompact_iff_compactSpace.mpr e.compactSpace
  obtain ⟨I,_,B,r,_⟩ := hull_cells compact hull
    (fun i : Empty => Empty.elim i)
  obtain ⟨J,inst,A,reg,mark,_⟩ := B.mark_hulls h
  let f := Subtype.val ∘ e
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have range_f : range f = M := by
    rw [show f = Subtype.val ∘ e from rfl,range_comp,e.surjective.range_eq,image_univ,Subtype.range_val]
  have line : range (fun s => (e (γ s)).val) = f '' range γ := range_comp f γ
  rw [line] at h mark
  obtain ⟨d,_,curve,dim⟩ := A.marked_curve emb ((reg.trans r).trans range_f.symm) h mark
  exact ⟨⟨A.V,A.K,d,A.vertex_used,curve,dim⟩⟩

end
end WeakSakuma
end
end

/-! ## CappedCircles -/
section


/-!
# Closed double curves and the disks they bound

The two-to-one bound and the orientation computation give simple
projected circles. The finite segment description supplies an embedded filling in the source for each parameterized circle.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Position
noncomputable section

structure CappedPair {X : Type} [TopologicalSpace X] (f : StandardDisk → X) (U : Set X)
    (γ η : T → StandardDisk) : Prop where
  emb : IsEmbedding γ
  cont : Continuous η
  dis : Disjoint (range γ) (range η)
  agree : ∀ s, f (η s) = f (γ s)
  projected : IsEmbedding (f ∘ γ)
  cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
    ∀ s, d (diskBoundary s) = γ s
  other : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
    ∀ s, d (diskBoundary s) = η s
  inside : range (f ∘ γ) ⊆ U

namespace Position.Decomposition
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U} {M : Mesh q D}

theorem capped {u : Orientation M.V} {v : M.V → R3}
    (F : Decomposition M.K v M.W (doubleCoords M.coord E.shadow))
    (inj : u.Coherent M.K) {G} (field : F.Field u G) (protect : M.Protected E) (two : AtMostTwo E.shadow) :
    ∃ (L : Type) (_ : Fintype L) (γ η : L → T → StandardDisk),
      (∀ i, CappedPair E.shadow U (γ i) (η i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (E.shadow ∘ γ i)) (range (E.shadow ∘ γ j))) ∧
      ∀ z, (∃ w, z ≠ w ∧ E.shadow z = E.shadow w) ↔
        ∃ i, z ∈ range (γ i) ∪ range (η i) := by
  classical
  obtain ⟨L,inst,δ,emb,seg,sep,sub,cov,avoid⟩ := projected_circles M.coord F inj
    (fun i => right_ne_zero_of_mul (field.branch_sign i (.inl ⟨rfl,rfl⟩)).ne)
  have mem (i s) : δ i s ∈ ⋃ j, range (δ j) := mem_iUnion.mpr ⟨i,s,rfl⟩
  choose z hit eq using fun i s => sub (mem i s)
  let γ i s := (z i s).1
  let η i s := (z i s).2
  have ne i s : γ i s ≠ η i s := (hit i s).1
  have agree i s : E.shadow (η i s) = E.shadow (γ i s) := (hit i s).2.symm
  have unique {i j s t} (e : E.shadow (γ i s) = E.shadow (γ j t)) : i = j ∧ s = t := by
    have same : δ i s = δ j t := by
      by_cases h : γ i s = γ j t
      · have k : η i s = η j t :=
          two _ _ _ (ne i s) (h.symm ▸ ne j t) (agree i s).symm (e.trans (agree j t).symm)
        rw [← eq,← eq]
        exact congrArg _ (Prod.ext h k)
      have l := two _ _ _ (ne i s) h (agree i s).symm e
      have r := two _ _ _ (ne j t) (Ne.symm h) (agree j t).symm e.symm
      have swap : (δ i s).swap = δ j t := by
        rw [← eq,← eq]
        change pairCoords M.coord (η i s,γ i s) = pairCoords M.coord (γ j t,η j t)
        rw [l,r]
      exact (avoid _ (mem i s) (swap.symm ▸ mem j t)).elim
    obtain rfl : i = j := Classical.byContradiction fun d =>
      disjoint_left.mp (sep i j d) ⟨s,same⟩ (mem_range_self t)
    exact ⟨rfl,(emb _).injective same⟩
  have lift (i) (d : T → StandardDisk) (P : Coords M.V →L[ℝ] (M.V → ℝ))
      (hd : ∀ s, (M.coord (d s)).val = P (δ i s)) (one : Injective d) :
      IsEmbedding d ∧ ∃ c : StandardDisk → StandardDisk, IsClosedEmbedding c ∧
        ∀ s, c (diskBoundary s) = d s := by
    have h : Subtype.val ∘ M.coord ∘ d = P ∘ δ i := funext hd
    have cd : Continuous d := (IsEmbedding.subtypeVal.comp M.coord.isEmbedding).continuous_iff.mpr
      (show Continuous (Subtype.val ∘ M.coord ∘ d) by rw [h]; exact P.continuous.comp (emb i).continuous)
    have poly : Segments (range fun s => (M.coord (d s)).val) := by
      change Segments (range (Subtype.val ∘ M.coord ∘ d))
      rw [h,range_comp]
      obtain ⟨J,fin,a,b,m⟩ := seg i
      refine ⟨J,fin,P ∘ a,P ∘ b,?_⟩
      rw [m,image_iUnion]
      exact iUnion_congr fun j => image_segment ℝ P.toLinearMap.toAffineMap (a j) (b j)
    obtain ⟨C⟩ := flat_loop_of_hulls M.coord (M.K.hulls M.dim) poly.hulls
    exact ⟨(cd.isClosedEmbedding one).isEmbedding,C.cap (cd.isClosedEmbedding one)⟩
  refine ⟨L,inst,γ,η,?_,?_,?_⟩
  · intro i
    have proj : Injective (E.shadow ∘ γ i) := fun _ _ h => (unique h).2
    obtain ⟨left,cap⟩ := lift i (γ i) (ContinuousLinearMap.fst ℝ _ _)
      (fun s => congrArg Prod.fst (eq i s)) (proj.of_comp)
    obtain ⟨right,other⟩ := lift i (η i) (ContinuousLinearMap.snd ℝ _ _)
      (fun s => congrArg Prod.snd (eq i s)) (fun s t h => proj
        ((agree i s).symm.trans ((congrArg E.shadow h).trans (agree i t))))
    refine ⟨left,right.continuous,?_,agree i,
      ((E.continuous.comp left.continuous).isClosedEmbedding proj).isEmbedding,cap,other,?_⟩
    · apply disjoint_left.mpr
      rintro _ ⟨s,rfl⟩ ⟨t,h⟩
      obtain rfl : t = s := proj ((agree i t).symm.trans (congrArg E.shadow h))
      exact ne i t h.symm
    rintro _ ⟨s,rfl⟩
    have small : ‖(γ i s).val‖ < M.b :=
      lt_of_not_ge fun h => ne i s (protect _ _ h (agree i s).symm)
    exact E.inside _ ((small.trans M.lt).trans M.small)
  · intro i j n
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,h⟩
    exact n (unique h.symm).1
  intro y
  constructor
  · rintro ⟨w,n,h⟩
    rcases cov (pairCoords M.coord (y,w)) ⟨(y,w),⟨n,h⟩,rfl⟩ with u|u
    · obtain ⟨i,s,m⟩ := mem_iUnion.mp u
      exact ⟨i,.inl ⟨s,M.coord.injective (Subtype.ext (congrArg Prod.fst ((eq i s).trans m)))⟩⟩
    obtain ⟨i,s,m⟩ := mem_iUnion.mp u
    exact ⟨i,.inr ⟨s,M.coord.injective (Subtype.ext (congrArg Prod.snd ((eq i s).trans m)))⟩⟩
  rintro ⟨i,⟨s,rfl⟩|⟨s,rfl⟩⟩
  · exact ⟨_,ne i s,(agree i s).symm⟩
  exact ⟨_,(ne i s).symm,agree i s⟩

end Position.Decomposition
end
end WeakSakuma
end
end

/-! ## FlatResolve -/
section


/-!
# Finite plane control under simultaneous surgery

For each paired double circle require finite plane covers only for the two
joining strips in its chart. The chart may be reparametrized and the source
pieces need not themselves be triangulated. The assembled disk inherits a
finite plane cover in the projection.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Crossing
noncomputable section

variable {X : Type} [TopologicalSpace X] {f : StandardDisk → X}
    {U : Set X} {q : X → R3}

variable [T2Space X] {C : T → X}

/-- The chosen components are disjoint in the target. Use their paired
parametrizations directly on the two axes of the joining charts. -/
theorem flat_resolve {K : Type} [Fintype K] {a b : K → T → StandardDisk}
    (pair : ∀ i, CappedPair f U (a i) (b i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (f ∘ a i)) (range (f ∘ a j)))
    (locus : ∀ z, (∃ w, z ≠ w ∧ f z = f w) ↔ ∃ i, z ∈ range (a i) ∪ range (b i))
    (fc : ∀ i, ∀ W : Set X, IsOpen W → range (f ∘ a i) ⊆ W →
      ∃ g : LocalCrossing f U (a i) (b i), range g.chart ⊆ W ∧
        ∀ c : Bool, FlatCover (range (fun p : T × I => q (g.box c (p.1,lo p.2,hi p.2)))) 2)
    (cf : Continuous f) (bd : ∀ s, f (diskBoundary s) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → f z ∈ U)
    (old : FlatCover (range (q ∘ f)) 2) :
    ∃ e : StandardDisk → X, IsClosedEmbedding e ∧
      (∀ s, e (diskBoundary s) = C s) ∧
      (∀ z : StandardDisk, ‖z.val‖ < 1 → e z ∈ U) ∧ FlatCover (range (q ∘ e)) 2 := by
  classical
  obtain ⟨W,op,sub,dis⟩ := finite_disjoint_neighborhoods (fun i => range (f ∘ a i))
    (fun i => isCompact_range (pair i).projected.continuous) sep
  choose g bound flat using (fun i => fc i (W i) (op i) (sub i))
  let joined (k : K × Bool) := range (q ∘ (g k.1).box k.2 ∘ north)
  let pieces := range (q ∘ f) ∪ ⋃ k, joined k
  have cover : FlatCover pieces 2 :=
    old.union (flatCover_iUnion (fun k : K × Bool => flat k.1 k.2))
  have keep : range f ⊆ q ⁻¹' pieces := by
    rintro _ ⟨z,rfl⟩
    exact .inl ⟨z,rfl⟩
  obtain ⟨d,em,rim,inside,sub⟩ := LocalCrossing.resolve_in g (fun i => (pair i).dis)
    (fun i j ne => (dis i j ne).mono (bound i) (bound j)) locus cf bd prop keep
    (fun i b _ ⟨p,e⟩ => .inr (mem_iUnion.mpr ⟨(i,b),p,congrArg q e⟩))
  refine ⟨d,em,rim,inside,cover.mono ?_⟩
  rintro _ ⟨z,rfl⟩
  exact sub (mem_range_self z)

end
end WeakSakuma
end
end

/-! ## FlatAxes -/
section

/-!
# Affine transverse restrictions

Finite plane control for every affine traversal of the two transverse
coordinates persists when either coordinate is contracted or reversed
affinely. The circle coordinate is unrestricted.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

def FlatAxes (k : T × I × I → R3) : Prop :=
  ∀ a b : I → I, (∃ c d : ℝ, ∀ t : I, (a t).val = c + d*t.val) →
    (∃ c d : ℝ, ∀ t : I, (b t).val = c + d*t.val) →
    FlatCover (range (fun p : T × I => k (p.1,a p.2,b p.2))) 2

def AffineLevel (a : I → I) : Prop := ∃ c d : ℝ, ∀ t : I, (a t).val = c + d*t.val

theorem AffineLevel.comp {a b : I → I} (ha : AffineLevel a) (hb : AffineLevel b) :
    AffineLevel (a ∘ b) := by
  obtain ⟨c,d,ca⟩ := ha
  obtain ⟨e,g,cb⟩ := hb
  refine ⟨c + d*e,d*g,fun t => ?_⟩
  rw [comp_apply,ca,cb]
  ring

theorem FlatAxes.restrict {k : T × I × I → R3} {a b : I → I} (h : FlatAxes k)
    (ha : AffineLevel a) (hb : AffineLevel b) :
    FlatAxes (fun p : T × I × I => k (p.1,a p.2.1,b p.2.2)) :=
  fun u v hu hv => h (a ∘ u) (b ∘ v) (ha.comp hu) (hb.comp hv)

theorem FlatAxes.strips {X : Type} [TopologicalSpace X] {f : StandardDisk → X}
    {U : Set X} {γ η : T → StandardDisk} {q : X → R3}
    (g : LocalCrossing f U γ η) (h : FlatAxes (q ∘ g.chart)) (b : Bool) :
    FlatCover (range (fun p : T × I =>
      q (g.box b (p.1,Crossing.lo p.2,Crossing.hi p.2)))) 2 := by
  have l : AffineLevel Crossing.lo := ⟨0,1/2,fun t => by simp [Crossing.lo]; ring⟩
  have r : AffineLevel Crossing.hi := ⟨1/2,1/2,fun t => by simp [Crossing.hi]; ring⟩
  cases b
  · exact h _ _ l r
  · exact h _ _ r l

end
end WeakSakuma
end
end

/-! ## AffineLift -/
section

/-!
# Lifting one common affine contraction of a tube

The inverse branch over the graph defines a candidate lift on a neighborhood
of the central circle. Its image there is locally injective at each point of
the circle. Compactness gives an injectivity neighborhood for the whole
circle before contracting both transverse parameters once.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Metric
noncomputable section

/-- Affine contractions fixing the middle of the transverse interval. -/
def squeeze (c t : I) : I := Icc.convexComb halfLevel t c

theorem squeeze_strict {c : I} (p : 0 < c) : StrictMono (squeeze c) :=
  fun u v h => add_lt_add_right (mul_lt_mul_of_pos_left (show u.val < v.val from h)
    (show 0 < c.val from p)) ((1-c.val)*halfLevel.val)

theorem squeeze_emb {c : I} (p : 0 < c) : IsEmbedding (squeeze c) := by
  have k : Continuous (squeeze c) :=
    Icc.continuous_convexComb_prod.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  exact (k.isClosedEmbedding (squeeze_strict p).injective).isEmbedding

theorem squeeze_affine (c : I) : AffineLevel (squeeze c) :=
  ⟨(1-c.val)*halfLevel.val,c.val,fun _ => rfl⟩

theorem squeeze_center (c : I) : squeeze c halfLevel = halfLevel :=
  Icc.convexComb_eq _ _

theorem shrink_affine {O : Set (T × I × I)} (op : IsOpen O)
    (inO : ∀ s, (s,halfLevel,halfLevel) ∈ O) :
    ∃ r : I → I, IsEmbedding r ∧ AffineLevel r ∧ r halfLevel = halfLevel ∧
      ∀ s u v, (s,r u,r v) ∈ O := by
  let g (z : (T × I × I) × I) :=
    (z.1.1,squeeze z.2 z.1.2.1,squeeze z.2 z.1.2.2)
  have cg : Continuous g := by unfold g squeeze Icc.convexComb; fun_prop
  have m : univ ×ˢ {0} ⊆ g ⁻¹' O := by
    rintro ⟨⟨s,u,v⟩,c⟩ ⟨_,rfl⟩
    simpa [g,squeeze] using inO s
  obtain ⟨A,B,_,oB,full,center,inc⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (op.preimage cg) m
  have z : (0:I) ∈ closure (Ioi (0:I)) := by
    rw [closure_Ioi' ⟨1,zero_lt_one⟩]
    exact le_rfl
  obtain ⟨c,i,p⟩ := mem_closure_iff.mp z B oB (center rfl)
  exact ⟨squeeze c,squeeze_emb p,squeeze_affine c,squeeze_center c,fun s u v =>
    inc (show ((s,u,v),c) ∈ A ×ˢ B from ⟨full trivial,i⟩)⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
    {γ η : T → StandardDisk} {U : Set X}

theorem ProjectedGerm.affine_lift (G : ProjectedGerm q f γ η)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (emb : IsEmbedding (f ∘ γ)) (sub : range (f ∘ γ) ⊆ U) :
    ∃ (r : I → I) (j : T × I × I → X), IsEmbedding r ∧ AffineLevel r ∧
      r halfLevel = halfLevel ∧ IsEmbedding j ∧ (∀ s, j (s,halfLevel,halfLevel) = f (γ s)) ∧
      ∀ s u v, q (j (s,u,v)) = G.k (s,r u,r v) := by
  obtain ⟨c,core,inv⟩ := Perturb.graph_chart home op ⟨f ∘ γ,emb.continuous⟩
    isCompact_univ univ_nonempty (fun s _ => sub (mem_range_self s))
  let g (z : T × I × I) := (z.1,G.k z)
  let h (z : T × I × I) := (c (g z)).2
  let a (s : T) := (s,halfLevel,halfLevel)
  have ca : Continuous a := continuous_id.prodMk continuous_const
  have cg : Continuous g := continuous_fst.prodMk G.ck
  let O := g ⁻¹' c.source
  have oO : IsOpen O := c.open_source.preimage cg
  have mid (s) : g (a s) = (s,q (f (γ s))) := by simp only [g,a,G.hor,G.start]
  have near (s) : a s ∈ O := by
    change g (a s) ∈ c.source
    rw [mid]
    exact (core s (mem_univ _)).1
  have hm (s) : h (a s) = f (γ s) := by
    change (c (g (a s))).2 = _
    rw [mid]
    exact congrArg Prod.snd (core s (mem_univ _)).2
  have hc : ContinuousOn h O := (c.continuousOn.comp cg.continuousOn (fun _ hz => hz)).snd
  have proj (z) (hz : z ∈ O) : q (h z) = G.k z := (inv _ hz).2
  have inj : InjOn h (range a) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    rw [hm,hm] at e
    exact congrArg a (emb.injective e)
  obtain ⟨V,ov,sv,iv⟩ := inj.exists_isOpen_superset (isCompact_range ca)
    (by rintro _ ⟨s,rfl⟩; exact hc.continuousAt (oO.mem_nhds (near s)))
    (by
      rintro _ ⟨s,rfl⟩
      obtain ⟨B,n,b⟩ := G.loc s
      refine ⟨O ∩ B,Filter.inter_mem (oO.mem_nhds (near s)) n,?_⟩
      intro x hx y hy e
      apply b hx.2 hy.2
      rw [← proj x hx.1,← proj y hy.1,e])
  obtain ⟨r,er,ar,fix,small⟩ :=
    shrink_affine (oO.inter ov) (fun s => ⟨near s,sv (mem_range_self s)⟩)
  let R : T × I × I → T × I × I := Prod.map id (Prod.map r r)
  have eR : IsEmbedding R := IsEmbedding.id.prodMap (er.prodMap er)
  have mem (z) : R z ∈ O ∩ V := small z.1 z.2.1 z.2.2
  have cj : Continuous (h ∘ R) := hc.comp_continuous eR.continuous (fun z => (mem z).1)
  have ij : Injective (h ∘ R) := fun x y e => eR.injective (iv (mem x).2 (mem y).2 e)
  refine ⟨r,h ∘ R,er,ar,fix,(cj.isClosedEmbedding ij).isEmbedding,?_,fun s u v => ?_⟩
  · intro s
    change h (s,r halfLevel,r halfLevel) = _
    rw [fix]
    exact hm s
  · exact proj _ (mem (s,u,v)).1

end
end WeakSakuma
end
end

/-! ## BandInterior -/
section


/-!
# Interior of a filled source annulus

A closed embedded disk has relatively open interior in the source.
Only its rim can meet the original boundary. Applying this to the
disk furnished by splicing the cap removes two topological obligations
from the construction of a source annulus.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section

def diskPlane : StandardDisk → ℝ × ℝ :=
  Complex.equivRealProdCLM.toHomeomorph ∘ Subtype.val

theorem diskPlane_emb : IsEmbedding diskPlane :=
  Complex.equivRealProdCLM.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal

/-- Planar openness gives both relative openness and avoidance of the rim. -/
theorem inside_of_open {U : Set StandardDisk} (op : IsOpen (diskPlane '' U)) :
    IsOpen U ∧ ∀ s, diskBoundary s ∉ U := by
  let h := Complex.equivRealProdCLM.toHomeomorph
  have og : IsOpen (h '' (Subtype.val '' U)) := by rw [← image_comp]; exact op
  have ov : IsOpen (Subtype.val '' (U)) := by
    simpa only [preimage_image_eq _ h.injective] using og.preimage h.continuous
  constructor
  · simpa only [preimage_image_eq _ Subtype.val_injective] using
      ov.preimage (show Continuous (Subtype.val : StandardDisk → ℂ) from continuous_subtype_val)
  intro s hs
  have sub : Subtype.val '' (U) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hs' := interior_maximal sub ov (mem_image_of_mem Subtype.val hs)
  rw [interior_closedBall',Metric.mem_ball,dist_zero_right,diskBoundary,diskPoint_norm] at hs'
  simp at hs'

/-- The image of a disk with its rim deleted is open in the ambient plane. -/
theorem embedded_disk_inside {E : StandardDisk → StandardDisk} (e : IsEmbedding E) :
    IsOpen (range E \ range (E ∘ diskBoundary)) ∧
      ∀ s, diskBoundary s ∉ range E \ range (E ∘ diskBoundary) := by
  let B := {x : StandardDisk | ‖x.val‖ < 1}
  have eq : range E \ range (E ∘ diskBoundary) = E '' B := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,rfl⟩,hz⟩
      rcases disk_cases z with ⟨s,rfl⟩ | h
      · exact (hz ⟨s,rfl⟩).elim
      exact ⟨z,h,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨⟨z,rfl⟩,?_⟩
      rintro ⟨s,hs⟩
      exact no_edge hz s (e.injective hs)
  rw [eq]
  apply inside_of_open
  rw [← image_comp]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have o : IsOpen B := isOpen_lt continuous_subtype_val.norm continuous_const
  exact plane_image (o.mem_nhds hz) hz (diskPlane_emb.continuous.comp e.continuous)
    (diskPlane_emb.injective.comp e.injective).injOn

namespace OneBand

/-- Splice a cap and an annulus along the inner rim, checking boundary
avoidance only on the outer rim. -/
def attach {γ : T → StandardDisk} (band : T × I → StandardDisk)
    (emb : IsEmbedding band) (center : range (fun s => band (s,halfLevel)) = range γ)
    (cap : StandardDisk → StandardDisk) (disk : IsEmbedding cap)
    (seam : range (fun s => band (s,1)) = range (cap ∘ diskBoundary))
    (clean : ∀ z, ‖z.val‖ < 1 → cap z ∉ range band)
    (outer : ∀ s, diskBoundary s ∉ range (fun t => band (t,0))) : OneBand γ := by
  have inside : IsOpen ((range band ∪ range cap) \ range (fun s => band (s,0))) ∧
      ∀ s, diskBoundary s ∉ range band ∪ range cap := by
    obtain ⟨E,e,bd,im⟩ := splice_cap emb disk seam clean
    have h := embedded_disk_inside e.isEmbedding
    rw [im,show E ∘ diskBoundary = fun s => band (s,0) from funext bd] at h
    exact ⟨h.1,fun s hs => h.2 s ⟨hs,outer s⟩⟩
  exact ⟨band,emb,center,cap,disk,seam,clean,inside.1,inside.2⟩

end OneBand
end
end WeakSakuma
end
end

/-! ## BandOpen -/
section

/-!
# Interior of an embedded annular strip

In a short interval of the lifted angular parameter and an open interval
of the transverse parameter, the strip is an embedded planar patch.
Its image is therefore open in the complex plane and avoids the disk rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section
variable {b : T × I → StandardDisk}

theorem band_interior (eb : IsEmbedding b) :
    IsOpen (b '' {p : T × I | 0 < p.2 ∧ p.2 < 1}) ∧
      ∀ s, diskBoundary s ∉ b '' {p : T × I | 0 < p.2 ∧ p.2 < 1} := by
  let U := {p : T × I | 0 < p.2 ∧ p.2 < 1}
  let j := diskPlane
  have ej := diskPlane_emb
  apply inside_of_open
  show IsOpen (j '' (b '' U))
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨_,⟨⟨s,t⟩,⟨lo,hi⟩,rfl⟩,rfl⟩
  have cov : IsCoveringMap modOne := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨A,oA,mA,ia⟩ := cov.isLocalHomeomorph.isLocallyInjective 0
  let c := Set.projIcc (0:ℝ) 1 zero_le_one
  have cc : Continuous c := continuous_projIcc
  let f : ℝ × ℝ → T × I := fun x => (s + modOne x.1,c x.2)
  have cf : Continuous f :=
    (continuous_const.add (modOne_cont.comp continuous_fst)).prodMk (cc.comp continuous_snd)
  let R := A ×ˢ Ioo (0:ℝ) 1
  have nh : R ∈ 𝓝 ((0:ℝ),t.val) :=
    (oA.prod isOpen_Ioo).mem_nhds ⟨mA,lo,hi⟩
  have restrict (x : ℝ × ℝ) (hx : x ∈ R) : (f x).2.val = x.2 := by
    change (Set.projIcc (0:ℝ) 1 zero_le_one x.2).val = x.2
    rw [Set.projIcc_of_mem _ (show x.2 ∈ Icc (0:ℝ) 1 from ⟨hx.2.1.le,hx.2.2.le⟩)]
  have same : f (0,t.val) = (s,t) := by
    apply Prod.ext
    · simp [f]
    exact Subtype.ext (restrict _ (mem_of_mem_nhds nh))
  have inj : InjOn (j ∘ b ∘ f) R := by
    intro x hx y hy eq
    have k : f x = f y := eb.injective (ej.injective eq)
    have m : s + modOne x.1 = s + modOne y.1 := congrArg Prod.fst k
    exact Prod.ext (ia hx.1 hy.1 (add_left_cancel m))
      ((restrict _ hx).symm.trans ((congrArg (fun p : T × I => p.2.val) k).trans (restrict _ hy)))
  have around := plane_interior nh
    (ej.continuous.comp (eb.continuous.comp cf)).continuousOn inj
  simp only [comp_apply,same] at around
  apply mem_of_superset around
  rintro _ ⟨x,hx,rfl⟩
  have into : f x ∈ U := by
    change 0 < (f x).2.val ∧ (f x).2.val < 1
    rw [restrict x hx]
    exact hx.2
  exact mem_image_of_mem j (mem_image_of_mem b into)

theorem band_open (eb : IsEmbedding b) :
    IsOpen (b '' {p : T × I | 0 < p.2 ∧ p.2 < 1}) := (band_interior eb).1

theorem band_inside (eb : IsEmbedding b) (s : T) {t : I} (lo : 0 < t) (hi : t < 1)
    (r : T) : b (s,t) ≠ diskBoundary r := by
  exact fun bad => (band_interior eb).2 r ⟨(s,t),⟨lo,hi⟩,bad⟩

end
end WeakSakuma
end
end

/-! ## BandSide -/
section


/-!
# The exterior side of an embedded band

A band through the rim of an embedded disk has a whole side outside
the disk. Each open half stays on one side of the rim by connectedness.
If both entered the disk, the band would pull back to an embedded band
in the standard disk whose middle circle met the boundary.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

/-- Once a connected set of levels on one side meets the disk, the
entire subband on those levels lies in its interior. -/
theorem band_side_in {b : T × I → StandardDisk} (eb : IsEmbedding b)
    {d : StandardDisk → StandardDisk} (ed : IsEmbedding d)
    (seam : range (fun s => b (s,halfLevel)) = range (d ∘ diskBoundary))
    {U : Set I} (hu : IsPreconnected U) (off : halfLevel ∉ U)
    {s : T} {t : I} (ht : t ∈ U) (hit : b (s,t) ∈ range d) :
    b '' (univ ×ˢ U) ⊆ range d \ range (d ∘ diskBoundary) := by
  have avoid : ∀ x ∈ b '' (univ ×ˢ U), x ∉ range (d ∘ diskBoundary) := by
    rw [← seam]
    rintro _ ⟨⟨u,v⟩,⟨_,hv⟩,rfl⟩ ⟨w,hw⟩
    have eq : halfLevel = v := congrArg Prod.snd (eb.injective hw)
    exact off (eq.symm ▸ hv)
  have hs : b (s,t) ∈ b '' (univ ×ˢ U) := ⟨(s,t),⟨mem_univ _,ht⟩,rfl⟩
  have conn := (isPreconnected_univ.prod hu).image b eb.continuous.continuousOn
  refine conn.subset_left_of_subset_union (embedded_disk_inside ed).1
    (isCompact_range ed.continuous).isClosed.isOpen_compl
    (disjoint_left.mpr fun _ h k => k h.1) ?_ ⟨_,hs,hit,avoid _ hs⟩
  intro x hx
  by_cases h : x ∈ range d
  · exact .inl ⟨h,avoid _ hx⟩
  exact .inr h

/-- At least one of the two sides of the band is outside the filling. -/
theorem band_side
    {b : T × I → StandardDisk} (eb : IsEmbedding b)
    {d : StandardDisk → StandardDisk} (ed : IsEmbedding d)
    (seam : range (fun s => b (s,halfLevel)) = range (d ∘ diskBoundary)) :
    (∀ s t, t < halfLevel → b (s,t) ∉ range d) ∨
    (∀ s t, halfLevel < t → b (s,t) ∉ range d) := by
  by_contra! h
  obtain ⟨⟨s,t,lt,hl⟩,⟨p,q,gt,hr⟩⟩ := h
  have left := band_side_in eb ed seam (isPreconnected_Iio (a := halfLevel))
    (lt_irrefl halfLevel) lt hl
  have right := band_side_in eb ed seam (isPreconnected_Ioi (a := halfLevel))
    (lt_irrefl halfLevel) gt hr
  have center (u : T) : b (u,halfLevel) ∈ range (d ∘ diskBoundary) := by
    rw [← seam]
    exact ⟨u,rfl⟩
  have mem (x : T × I) : ∃ z, d z = b x := by
    obtain ⟨u,v⟩ := x
    rcases lt_trichotomy v halfLevel with hu | rfl | hu
    · exact (left ⟨(u,v),⟨mem_univ _,hu⟩,rfl⟩).1
    · obtain ⟨r,e⟩ := center u
      exact ⟨diskBoundary r,e⟩
    · exact (right ⟨(u,v),⟨mem_univ _,hu⟩,rfl⟩).1
  choose f hf using mem
  have ef : IsEmbedding f := ed.of_comp_iff.mp (by rw [show d ∘ f = b from funext hf]; exact eb)
  obtain ⟨r,eq⟩ := center 0
  have lo : 0 < halfLevel := by change (0 : ℝ) < 1/2; norm_num
  have hi : halfLevel < 1 := by change (1 : ℝ)/2 < 1; norm_num
  exact band_inside ef 0 lo hi r (ed.injective ((hf _).trans eq.symm))

end
end WeakSakuma
end
end

/-! ## ClipBlend -/
section
@[expose] public section
namespace WeakSakuma.Position
noncomputable section

def cut (t u : ℝ) := max (-t) (min u t)

theorem cut_zero (u : ℝ) : cut 0 u = 0 := by
  rw [cut,neg_zero,max_eq_left (min_le_right _ _)]

theorem cut_one {u : ℝ} (h : u ∈ Set.Icc (-1:ℝ) 1) : cut 1 u = u := by
  rw [cut,min_eq_left h.2,max_eq_right h.1]

/-- Both variables of clipping are nonexpanding. -/
private theorem bound {f : ℝ → ℝ} (h : LipschitzWith 1 f) (x y : ℝ) :
    |(f x - f y)/(x-y)| ≤ 1 ∧ f x - f y = (x-y) * ((f x - f y)/(x-y)) := by
  by_cases e : x = y
  · simp [e]
  have d : |f x - f y| ≤ |x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.dist_le_mul x y
  rw [abs_div,div_le_one (abs_pos.mpr (sub_ne_zero.mpr e)),mul_div_cancel₀ _ (sub_ne_zero.mpr e)]
  exact ⟨d,rfl⟩

theorem cut_width_slope (t r u : ℝ) :
    ∃ a ∈ Set.Icc (-1:ℝ) 1, cut t u - cut r u = (t-r)*a := by
  have neg : LipschitzWith 1 (fun x : ℝ => -x) := LipschitzWith.of_dist_le_mul fun x y => by simp
  have lip : LipschitzWith 1 (fun x => cut x u) := by
    simpa [cut] using neg.max (LipschitzWith.id.const_min u)
  obtain ⟨h,e⟩ := bound lip t r
  exact ⟨_,abs_le.mp h,e⟩

theorem cut_height_slope (t u w : ℝ) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, cut t u - cut t w = (u-w)*a := by
  have lip : LipschitzWith 1 (cut t) := (LipschitzWith.id.min_const t).const_max (-t)
  have mono : Monotone (cut t) := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  obtain ⟨h,e⟩ := bound lip u w
  refine ⟨_,⟨?_,(le_abs_self _).trans h⟩,e⟩
  rcases le_total w u with le|le
  · exact div_nonneg (sub_nonneg.mpr (mono le)) (sub_nonneg.mpr le)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (mono le)) (sub_nonpos.mpr le)

def blend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t u : ℝ) (a b : E) :=
  (u - cut t u) • a + cut t u • b

def joinMap (δ : ℝ) (C D A B P Q : R3) (t u v : ℝ) :=
  (1-t) • C + t • D + δ • blend t u A B + δ • blend t v P Q

end
end WeakSakuma.Position
end
end

/-! ## BlendMotion -/
section

/-!
# Moving the source strips by clipped affine formulas

On the segment from x to y we distribute the requested displacement r
between the endpoints. The amount allocated to y is r clipped at ±t.
The two parts have absolute values at most 1−t and t, respectively,
so the shifted point remains a convex combination in the same face.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
noncomputable section

private theorem uniform_motion {P : ℝ → Prop} (h : ∀ᶠ r : ℝ in 𝓝 0, P r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z : ℝ, |z| ≤ 1 → P (δ*z) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hd z hz
  apply he
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hd.1]
  exact (mul_le_of_le_one_right hd.1.le hz).trans_lt hd.2

variable {V : Type} [Fintype V] {K : Tower.Complex V} {S : Finset V}
    {W : Set V} {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}

theorem blend_motion {x y A B : V → ℝ} (p : present K S)
    (hx : x ∈ K.core S) (hy : y ∈ K.core S) (a : Tangent x A) (b : Tangent y B) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (-1:ℝ) 1,
      (1-t) • x + t • y + δ • blend t r A B ∈ K.points := by
  filter_upwards [uniform_motion (a.motion p hx),uniform_motion (b.motion p hy)] with δ ha hb t ht r hr
  obtain ⟨z,hz,ez⟩ := cut_width_slope 1 t r
  obtain ⟨w,hw,ew⟩ := cut_width_slope t 0 r
  rw [cut_one hr] at ez
  rw [cut_zero,sub_zero,sub_zero] at ew
  have eq : (1-t) • x + t • y + δ • blend t r A B =
      (1-t) • (x + (δ*z) • A) + t • (y + (δ*w) • B) := by
    unfold blend
    rw [ez,ew,smul_add,mul_smul,mul_smul,smul_comm δ (1-t),smul_comm δ t,
        smul_add (1-t),smul_add t,mul_smul,mul_smul,add_add_add_comm]
  rw [eq]
  exact (core_convex p (ha z (abs_le.mpr hz)) (hb w (abs_le.mpr hw)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)).1

namespace Decomposition
variable {D : Decomposition K v W Z} {G : Coords V → Coords V}

/-- The formula on segment i with its chosen ordering. -/
def Blended (D : Decomposition K v W Z) (G : Coords V → Coords V)
    (L : Coords V × ℝ → Coords V) : Prop :=
  ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ r ∈ Icc (-1:ℝ) 1,
    L ((1-t) • D.a i + t • D.b i,r) = blend t r (G (D.a i)) (G (D.b i))

theorem Field.shift (h : D.Field u G) {L : Coords V × ℝ → Coords V}
    (law : D.Blended G L) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ Z, ∀ r ∈ Icc (-1:ℝ) 1,
    x.1 + δ • (L (x,r)).1 ∈ K.points ∧ x.2 + δ • (L (x,r)).2 ∈ K.points := by
  have one (i : Pieces K Z) : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ x ∈ segment ℝ (D.a i) (D.b i), ∀ r ∈ Icc (-1:ℝ) 1,
      x.1 + δ • (L (x,r)).1 ∈ K.points ∧ x.2 + δ • (L (x,r)).2 ∈ K.points := by
    obtain ⟨ok,_⟩ := D.data.info i
    have a := h _ i (.inl rfl)
    have b := h _ i (.inr rfl)
    filter_upwards [blend_motion ok.1 (D.left i).1 (D.right i).1 a.1 b.1,
      blend_motion ok.2.1 (D.left i).2.1 (D.right i).2.1 a.2.1 b.2.1] with δ la lb
    rw [segment_eq_image]
    rintro _ ⟨t,ht,rfl⟩ r hr
    rw [law i t ht r hr]
    exact ⟨la t ht r hr,lb t ht r hr⟩
  filter_upwards [eventually_all.mpr one] with δ st x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover ▸ hx : x ∈ ⋃ j, segment ℝ (D.a j) (D.b j))
  exact st i x hi

end Decomposition
end
end WeakSakuma.Position
end
end

/-! ## BlendInj -/
section

/-!
# Injectivity of clipped interpolation

A difference in the axial coordinate perturbs the chord by a uniformly
bounded term times the strip width. Each transverse difference contributes
a convex combination of the two corresponding endpoint directions. The
coefficients for these two combinations need not agree.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Filter
noncomputable section

private def tilt (C D A B P Q : R3) (δ a b : ℝ) :=
  D-C + δ • (a • (B-A)) + δ • (b • (Q-P))

private theorem tilt_stable (C D A B P Q : R3) (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    vol (D-C) ((1-s) • A + s • B) ((1-t) • P + t • Q) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1,
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      0 < vol (tilt C D A B P Q δ a b) ((1-s) • A + s • B) ((1-t) • P + t • Q) *
        vol (D-C) ((1-s) • A + s • B) ((1-t) • P + t • Q) := by
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let F := fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
    vol (tilt C D A B P Q p.1 p.2.1 p.2.2.1)
      ((1-p.2.2.2.1) • A + p.2.2.2.1 • B) ((1-p.2.2.2.2) • P + p.2.2.2.2 • Q)
  have hk : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have cf : Continuous F := vol_cont (by unfold tilt; fun_prop) (by fun_prop) (by fun_prop)
  have uniform : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ p ∈ K, 0 < F (δ,p) * F (0,p) := by
    apply hk.eventually_forall_of_forall_eventually
    rintro ⟨a,b,s,t⟩ ⟨_,_,hs,ht⟩
    have nonzero : F (0,a,b,s,t) ≠ 0 := by simpa [F,tilt] using nz s hs t ht
    exact (cf.mul (cf.comp (continuous_const.prodMk continuous_snd))).continuousAt.eventually_const_lt
      (mul_self_pos.mpr nonzero)
  filter_upwards [uniform.filter_mono nhdsWithin_le_nhds] with δ hδ a ha b hb s hs t ht
  simpa [F,tilt] using hδ (a,b,s,t) ⟨ha,hb,hs,ht⟩

/-- Secants of the joining map stay independent and the endpoint
cross-sections retain their side. Both follow from the same sign estimate. -/
theorem joinMap_regular (C D A B P Q : R3)
    (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (D-C) ((1-s) • A + s • B) ((1-t) • P + t • Q) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∀ t r u v w z : ℝ, joinMap δ C D A B P Q t u v = joinMap δ C D A B P Q r w z →
        t = r ∧ u = w ∧ v = z) ∧
      (∀ t : ℝ, ∀ u ∈ Icc (-1:ℝ) 1, ∀ v ∈ Icc (-1:ℝ) 1,
        (0 < t → 0 < vol (joinMap δ C D A B P Q t u v-C) A P * vol (D-C) A P) ∧
        (t < 1 → 0 < vol (joinMap δ C D A B P Q t u v-D) B Q * vol (C-D) B Q)) := by
  filter_upwards [tilt_stable C D A B P Q nz,self_mem_nhdsWithin] with δ hδ hpos
  have pos : 0 < δ := hpos
  have sec (t r u v w z s p : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
      (cu : cut r u - cut r w = (u-w)*s) (cv : cut r v - cut r z = (v-z)*p) :
      ∃ X : R3, 0 < vol X ((1-s) • A + s • B) ((1-p) • P + p • Q) *
          vol (D-C) ((1-s) • A + s • B) ((1-p) • P + p • Q) ∧
        joinMap δ C D A B P Q t u v - joinMap δ C D A B P Q r w z =
          (t-r) • X + (δ*(u-w)) • ((1-s) • A + s • B) -
            (-(δ*(v-z))) • ((1-p) • P + p • Q) := by
    obtain ⟨a,ha,ea⟩ := cut_width_slope t r u
    obtain ⟨b,hb,eb⟩ := cut_width_slope t r v
    refine ⟨_,hδ a ha b hb s hs p hp,?_⟩
    -- Take the secant in each strip in two steps, first along the chord,
    -- then at the fixed cross-section r. Both transverse coordinates use it.
    have delta (A B : R3) (u w a s : ℝ) (l : cut t u - cut r u = (t-r)*a)
        (m : cut r u - cut r w = (u-w)*s) :
        δ • blend t u A B - δ • blend r w A B =
          (t-r) • (δ • (a • (B-A))) + (δ*(u-w)) • ((1-s) • A + s • B) := by
      have d : cut t u - cut r w = (t-r)*a + (u-w)*s := by
        rw [← l,← m,sub_add_sub_cancel]
      rw [← smul_sub,blend,blend,add_sub_add_comm,← sub_smul,← sub_smul,sub_sub_sub_comm,d,
        ← AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module',
        smul_comm (t-r) δ,mul_smul,← smul_add,sub_smul,sub_add_eq_add_sub,
        add_sub_assoc,← smul_sub,add_smul,mul_smul,mul_smul,smul_add (u-w),
        add_comm _ ((u-w) • A),add_left_comm]
    rw [joinMap,joinMap,add_sub_add_comm,add_sub_add_comm,delta A B u w a s ea cu,
      delta P Q v z b p eb cv,← AffineMap.lineMap_apply_module,
      ← AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module',
      AffineMap.lineMap_apply_module',add_sub_add_right_eq_sub,← sub_smul,
      tilt,smul_add (t-r),smul_add (t-r),neg_smul,sub_neg_eq_add,
      ← add_assoc ((t-r) • (D-C)),← add_assoc,add_right_comm _ ((δ*(u-w)) • _)]
  constructor
  · intro t r u v w z eq
    obtain ⟨s,hs,e⟩ := cut_height_slope r u w
    obtain ⟨p,hp,f⟩ := cut_height_slope r v z
    obtain ⟨X,hX,dx⟩ := sec t r u v w z s p hs hp e f
    rw [eq,sub_self] at dx
    have coords := transverse_zero (left_ne_zero_of_mul hX.ne') dx
    exact ⟨sub_eq_zero.mp coords.1,sub_eq_zero.mp ((mul_eq_zero.mp coords.2.1).resolve_left pos.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp coords.2.2)).resolve_left pos.ne')⟩
  intro t u hu v hv
  have side (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (cu : cut r u = r*u) (cv : cut r v = r*v) :
      ∃ k > 0, vol (joinMap δ C D A B P Q t u v - ((1-r) • C + r • D))
        ((1-r) • A + r • B) ((1-r) • P + r • Q) *
        vol (D-C) ((1-r) • A + r • B) ((1-r) • P + r • Q) = (t-r)*k := by
    have zero : cut r 0 = 0 := by
      rw [cut,min_eq_left hr.1,max_eq_right (neg_nonpos.mpr hr.1)]
    obtain ⟨X,hX,dx⟩ := sec t r u v 0 0 r r hr hr
      (by rw [zero,sub_zero,sub_zero,cu,mul_comm]) (by rw [zero,sub_zero,sub_zero,cv,mul_comm])
    have e : joinMap δ C D A B P Q r 0 0 = (1-r) • C + r • D := by simp [joinMap,blend,zero]
    rw [e] at dx
    have det := left_ne_zero_of_mul hX.ne'
    exact ⟨_,hX,by rw [(div_eq_iff det).mp (volume_coordinates dx det).1,mul_assoc]⟩
  constructor
  · intro ht
    obtain ⟨k,hk,e⟩ := side 0 ⟨le_rfl,zero_le_one⟩ (by simp [cut_zero]) (by simp [cut_zero])
    simpa using (mul_pos (sub_pos.mpr ht) hk).trans_eq e.symm
  intro ht
  obtain ⟨k,hk,e⟩ := side 1 ⟨zero_le_one,le_rfl⟩ (by rw [cut_one hu,one_mul]) (by rw [cut_one hv,one_mul])
  have neg := e.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr ht) hk)
  have rev := vol_rev C D B Q
  rw [rev,mul_neg,neg_pos]
  simpa using neg

end
end WeakSakuma.Position
end
end

/-! ## BlendLocal -/
section

/-!
# A uniform width on a polygonal graph

For nearby points only edges containing the center matter. Different
edges at a center go to opposite sides of its transverse plane. The
width can be chosen for all edges together before the graph map is
specified.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Filter
noncomputable section

namespace BlendLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Follows (δ : ℝ) (C A B : E → R3) (a b : E) (k : E × ℝ × ℝ → R3) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, ∀ v ∈ Icc (-1:ℝ) 1,
    k ((1-t) • a + t • b,u,v) =
      joinMap δ (C a) (C b) (A a) (A b) (B a) (B b) t u v

def box := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

theorem piece (C A B : E → R3) (a b : E)
    (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (C b - C a) ((1-s) • A a + s • A b) ((1-t) • B a + t • B b) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, Follows δ C A B a b k →
      InjOn k (segment ℝ a b ×ˢ box) ∧
        ∀ p ∈ segment ℝ a b ×ˢ box, ∀ x, x = a ∨ x = b → p.1 ≠ x →
          ∃ y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
            0 < vol (k p - C x) (A x) (B x) * vol (C y - C x) (A x) (B x) := by
  filter_upwards [joinMap_regular _ _ _ _ _ _ nz] with δ reg k l
  have param (p : E × ℝ × ℝ) (hp : p ∈ segment ℝ a b ×ˢ box) :
      ∃ t ∈ Icc (0:ℝ) 1, p.1 = (1-t) • a + t • b ∧
        k p = joinMap δ (C a) (C b) (A a) (A b) (B a) (B b) t p.2.1 p.2.2 := by
    have m := hp.1
    rw [segment_eq_image] at m
    obtain ⟨t,ht,e⟩ := m
    exact ⟨t,ht,e.symm,(congrArg (fun x => k (x,p.2)) e.symm).trans
      (l t ht _ hp.2.1 _ hp.2.2)⟩
  constructor
  · intro x hx y hy eq
    obtain ⟨t,_,ex,dx⟩ := param x hx
    obtain ⟨r,_,ey,dy⟩ := param y hy
    obtain ⟨rfl,u,v⟩ := reg.1 _ _ _ _ _ _ (dx.symm.trans (eq.trans dy))
    exact Prod.ext (ex.trans ey.symm) (Prod.ext u v)
  intro p hp x e ne
  obtain ⟨t,ht,ep,d⟩ := param p hp
  have test := reg.2 t _ hp.2.1 _ hp.2.2
  rw [d]
  rcases e with rfl|rfl
  · exact ⟨b,.inl ⟨rfl,rfl⟩,test.1 (ht.1.lt_of_ne fun e => ne (by simpa [← e] using ep))⟩
  exact ⟨a,.inr ⟨rfl,rfl⟩,test.2 (ht.2.lt_of_ne fun e => ne (by simpa [e] using ep))⟩

theorem exclusive {u v w : ℝ} (a : 0 < w*u) (b : 0 < w*v) (c : u*v < 0) : False := by
  have e := mul_pos a b
  rw [mul_mul_mul_comm] at e
  exact e.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg w) c.le)

end BlendLocal
open BlendLocal

theorem blend_local {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {Z : Set E} (a b : J → E) (cover : Z = ⋃ i, segment ℝ (a i) (b i))
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i)
    (C A B : E → R3)
    (nz : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (C (b i) - C (a i)) ((1-s) • A (a i) + s • A (b i))
        ((1-t) • B (a i) + t • B (b i)) ≠ 0)
    (adj : ∀ i j, i ≠ j → ∀ x y z,
      (x = a i ∧ y = b i ∨ x = b i ∧ y = a i) →
      (x = a j ∧ z = b j ∨ x = b j ∧ z = a j) →
      vol (C y - C x) (A x) (B x) * vol (C z - C x) (A x) (B x) < 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k : E × ℝ × ℝ → R3,
      (∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ u ∈ Icc (-1:ℝ) 1, ∀ v ∈ Icc (-1:ℝ) 1,
        k ((1-t) • a i + t • b i,u,v) =
          joinMap δ (C (a i)) (C (b i)) (A (a i)) (A (b i)) (B (a i)) (B (b i)) t u v) →
      ∀ x ∈ Z, ∃ O ∈ 𝓝 (x,(0:ℝ),(0:ℝ)), InjOn k (O ∩ (Prod.fst ⁻¹' Z)) := by
  filter_upwards [eventually_all.mpr (fun i => piece C A B (a i) (b i) (nz i))] with δ reg k hk x _
  let S := {y | ∀ i, y ∈ segment ℝ (a i) (b i) → x ∈ segment ℝ (a i) (b i)}
  have m : S ∈ 𝓝 x := by
    apply eventually_all.mpr
    intro i
    by_cases e : x ∈ segment ℝ (a i) (b i)
    · exact Eventually.of_forall (fun _ _ => e)
    have closed : IsClosed (segment ℝ (a i) (b i)) := by
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    have off : ∀ᶠ y in 𝓝 x, y ∉ segment ℝ (a i) (b i) := closed.isOpen_compl.mem_nhds e
    exact off.mono fun _ ey f => (ey f).elim
  have h : Icc (-1:ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) zero_lt_one
  refine ⟨S ×ˢ box,prod_mem_nhds m (prod_mem_nhds h h),?_⟩
  rintro p ⟨⟨sp,bp⟩,hp⟩ q ⟨⟨sq,bq⟩,hq⟩ eq
  rw [mem_preimage,cover] at hp hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  by_cases e : i = j
  · subst j
    exact (reg i k (hk i)).1 ⟨hi,bp⟩ ⟨hj,bq⟩ eq
  have xi := sp i hi
  have xj := sq j hj
  by_cases pp : p.1 = x
  · exact (reg j k (hk j)).1 ⟨pp.symm ▸ xj,bp⟩ ⟨hj,bq⟩ eq
  by_cases qq : q.1 = x
  · exact (reg i k (hk i)).1 ⟨hi,bp⟩ ⟨qq.symm ▸ xi,bq⟩ eq
  obtain ⟨y,ey,l⟩ := (reg i k (hk i)).2 p ⟨hi,bp⟩ x (meet i j e x xi xj) pp
  obtain ⟨z,ez,r⟩ := (reg j k (hk j)).2 q ⟨hj,bq⟩ x (meet j i (Ne.symm e) x xj xi) qq
  rw [eq] at l
  exact (exclusive l r (adj i j e x y z ey ez)).elim

end
end WeakSakuma.Position
end
end

/-! ## BlendFlat -/
section

/-!
# The clipped joining strip lies in finitely many planes

The two parameters determine a finite choice of affine maps into space.
The same dimension bound applies to the strip and to a polyhedral disk.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set
noncomputable section

open Tame.Poly

theorem joinMap_flat (δ : ℝ) (C D A B P Q : R3) (a b c d : ℝ) :
    FlatCover (range (fun p : ℝ × ℝ =>
      joinMap δ C D A B P Q p.1 (a + b * p.2) (c + d * p.2))) 2 := by
  rw [← image_univ]
  apply FlatCover.of_form
  let w := Writes.ident (Set.univ : Set (ℝ × ℝ)) (id : ℝ × ℝ → ℝ × ℝ)
  have part (G H : R3) (r s : ℝ) :
      Form univ (fun p : ℝ × ℝ => blend p.1 (r + s * p.2) G H) := by
    have u := (Writes.const _ _ r).add (w.snd.mul s)
    have m := w.fst.neg.mx (u.mn w.fst)
    exact ((u.sub m).act G).add (m.act H)
  exact (((((Writes.const _ _ 1).sub w.fst).act C).add (w.fst.act D)).add
    ((part A B a b).smul δ)).add ((part P Q c d).smul δ)

end
end WeakSakuma.Position
end
end

/-! ## BlendPaste -/
section

/-!
# Continuous clipped displacement over the ordered double segments

On each closed segment the normalized distance from its first endpoint
recovers the segment parameter. The clipped formula gives the same
displacement at a common endpoint from either segment, for every
transverse parameter in the closed interval.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem chord_ratio (a b : E) (ne : a ≠ b) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1-t) • a + t • b - a‖ / ‖b-a‖ = t := by
  rw [← AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module',
    add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ht,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne.symm))]

theorem paste_blend [Fintype J] {Z : Set E} (a b : J → E)
    (cover : Z = ⋃ i, segment ℝ (a i) (b i)) (ne : ∀ i, a i ≠ b i)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i) (G : E → E) :
    ∃ L : E × ℝ → E, ContinuousOn L (Z ×ˢ Icc (-1:ℝ) 1) ∧
      (∀ x ∈ Z, L (x,0) = 0) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ r ∈ Icc (-1:ℝ) 1,
        L ((1-t) • a i + t • b i,r) = blend t r (G (a i)) (G (b i)) := by
  classical
  let S (i : J) := segment ℝ (a i) (b i) ×ˢ Icc (-1:ℝ) 1
  let g (i : J) (p : E × ℝ) :=
    blend (‖p.1 - a i‖ / ‖b i - a i‖) p.2 (G (a i)) (G (b i))
  have c (i : J) : Continuous (g i) := by
    unfold g blend cut
    fun_prop
  have endpoint (i j : J) (h : i ≠ j) (p : E × ℝ) (hi : p ∈ S i) (hj : p ∈ S j) :
      g i p = p.2 • G p.1 := by
    rcases p with ⟨x,r⟩
    have hr : r ∈ Icc (-1:ℝ) 1 := hi.2
    rcases meet i j h x hi.1 hj.1 with rfl | rfl
    · simp [g,blend,cut_zero]
    have eq := cut_one hr
    have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne i).symm)
    simp [g,div_self nz,blend,eq]
  let L : E × ℝ → E := fun p => if h : ∃ i, p ∈ S i then g h.choose p else 0
  have agree (i : J) : EqOn L (g i) (S i) := by
    intro p hp
    have h : ∃ i, p ∈ S i := ⟨i,hp⟩
    unfold L
    rw [dite_eq_left h]
    by_cases e : h.choose = i
    · rw [e]
    exact (endpoint _ _ e p h.choose_spec hp).trans
      (endpoint _ _ (Ne.symm e) p hp h.choose_spec).symm
  have closed (i : J) : IsClosed (S i) := by
    unfold S
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed.prod isClosed_Icc
  have rule (i : J) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) :
      L ((1-t) • a i + t • b i,r) = blend t r (G (a i)) (G (b i)) := by
    have m : ((1-t) • a i + t • b i,r) ∈ S i :=
      ⟨⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩,hr⟩
    rw [agree i m]
    simp only [g,chord_ratio _ _ (ne i) ht.1]
  refine ⟨L,?_,?_,rule⟩
  · rw [cover,iUnion_prod_const]
    exact (locallyFinite_of_finite S).continuousOn_iUnion closed
      (fun i => (c i).continuousOn.congr (agree i))
  · intro x hx
    rw [cover] at hx
    obtain ⟨i,h⟩ := mem_iUnion.mp hx
    rw [segment_eq_image] at h
    obtain ⟨t,ht,rfl⟩ := h
    have hz : cut t 0 = 0 := by
      rw [cut,min_eq_left ht.1,max_eq_right (neg_nonpos.mpr ht.1)]
    rw [rule i t ht 0 (by constructor <;> norm_num)]
    simp [blend,hz]

end
end WeakSakuma.Position
end
end

/-! ## BlendField -/
section

/-!
# A transverse field with piecewise affine strips

The signed displacement vanishes at the center. Its restrictions to
affine pairs of levels have image in a finite union of planes, without
requiring a piecewise linear parameter on the double circle.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {Z : Set (Coords V)} {D : Decomposition K v W Z}
    {G : Coords V → Coords V} {L : Coords V × ℝ → Coords V}

def clippedTube (v : V → R3) (δ : ℝ) (L : Coords V × ℝ → Coords V)
    (p : Coords V × ℝ × ℝ) : R3 :=
  combine v p.1.1 + δ • combine v (L (p.1,p.2.1)).1 + δ • combine v (L (p.1,p.2.2)).2

theorem Decomposition.Blended.form (law : D.Blended G L) (δ : ℝ) (i : Pieces K Z)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1)
    (w : ℝ) (hw : w ∈ Icc (-1:ℝ) 1) :
    clippedTube v δ L ((1-t) • D.a i + t • D.b i,r,w) =
    joinMap δ (combine v (D.a i).1) (combine v (D.b i).1)
      (combine v (G (D.a i)).1) (combine v (G (D.b i)).1)
      (combine v (G (D.a i)).2) (combine v (G (D.b i)).2) t r w := by
  have fst (a : ℝ) (z : Coords V) : (a • z).1 = a • z.1 := rfl
  have snd (a : ℝ) (z : Coords V) : (a • z).2 = a • z.2 := rfl
  simp only [clippedTube,law i t ht r hr,law i t ht w hw,joinMap,blend,
    Prod.fst_add,Prod.snd_add,fst,snd,mix_combine]

def signedLevel (t : I) : ℝ := t.val - 1/2

theorem signedLevel_mem (t : I) : signedLevel t ∈ Icc (-1:ℝ) 1 := by
  have p := half_pos (zero_lt_one : (0:ℝ) < 1)
  exact ⟨(neg_le_neg (half_lt_self zero_lt_one).le).trans
    (neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left t.property.1)),
    (sub_le_self _ p.le).trans t.property.2⟩

theorem Decomposition.Blended.flat_axes (law : D.Blended G L) (δ : ℝ)
    (x : T → Coords V) (mem : ∀ s, x s ∈ Z) :
    FlatAxes (clippedTube v δ L ∘ Prod.map x (Prod.map signedLevel signedLevel)) := by
  rintro a b ⟨c,d,ha⟩ ⟨e,f,hb⟩
  have all := flatCover_iUnion (fun i : Pieces K Z =>
    joinMap_flat δ (combine v (D.a i).1) (combine v (D.b i).1)
      (combine v (G (D.a i)).1) (combine v (G (D.b i)).1)
      (combine v (G (D.a i)).2) (combine v (G (D.b i)).2) (c-1/2) d (e-1/2) f)
  apply all.mono
  rintro _ ⟨⟨s,t⟩,rfl⟩
  obtain ⟨i,hx⟩ := mem_iUnion.mp (D.cover ▸ mem s : x s ∈ ⋃ i, segment ℝ (D.a i) (D.b i))
  rw [segment_eq_image] at hx
  obtain ⟨w,hw,eq⟩ := hx
  refine mem_iUnion.mpr ⟨i,(w,t.val),?_⟩
  change joinMap δ _ _ _ _ _ _ w (c-1/2+d*t.val) (e-1/2+f*t.val) =
    clippedTube v δ L (x s,signedLevel (a t),signedLevel (b t))
  rw [← eq,law.form δ i w hw _ (signedLevel_mem _) _ (signedLevel_mem _)]
  rw [show signedLevel (a t) = c-1/2+d*t.val by rw [signedLevel,ha,add_sub_right_comm],
      show signedLevel (b t) = e-1/2+f*t.val by rw [signedLevel,hb,add_sub_right_comm]]

end
end WeakSakuma.Position
end
end

end
