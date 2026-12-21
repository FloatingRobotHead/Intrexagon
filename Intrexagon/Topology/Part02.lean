module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.Foundations
public import Intrexagon.LocalGeometry
public import Intrexagon.TrefoilGeometry
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UrysohnsLemma
public import Intrexagon.Topology.Part01

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## TwoActive -/
section

/-!
# Active times on a listed plane

Restrict the two starting distance coordinates to real intervals of length
one half. On these pieces equal keys force equal real distance coordinates
at all four clocks. A cut at a time outside the plane therefore separates
the key images of the two closed halves of a compact family.

Consequently, over a connected set of keys an active clock can occur only
at the two ends of its range. Two active clocks leave only finitely many
lines. If the line is fixed, the same interval argument applied to the
line itself fixes all four distance coordinates. This also handles
straight subarcs, without a separate parametrization of their images.
-/
namespace Tame.Ray.Box.Rear
open Set Topology
noncomputable section
variable (K : Knot) {τ : ℝ}

/-- Both starting coordinates use a single real lift on this piece. -/
def qWindow (n : Bool → ℤ) : Set (FrameBase τ × LineParam) :=
  {x | ∀ b, lineCoordinate K.curve (through K x.2) (start x.1 b) ∈
    Icc ((n b : ℝ)/2) ((n b : ℝ)/2 + 1/2)}

theorem qWindow_closed (n : Bool → ℤ) : IsClosed (qWindow (τ := τ) K n) := by
  unfold qWindow
  rw [setOf_forall]
  exact isClosed_iInter fun b => isClosed_Icc.preimage
    ((line_normalization K).comp (continuous_snd.prodMk ((start_continuous b).comp continuous_fst)))

theorem qWindow_cover (x : FrameBase τ × LineParam) : ∃ n, x ∈ qWindow K n := by
  let q (b : Bool) := lineCoordinate K.curve (through K x.2) (start x.1 b)
  refine ⟨fun b => ⌊2 * q b⌋, fun b => ?_⟩
  change (⌊2 * q b⌋ : ℝ)/2 ≤ q b ∧ q b ≤ (⌊2 * q b⌋ : ℝ)/2 + 1/2
  constructor
  · linarith [Int.floor_le (2 * q b)]
  · linarith [Int.lt_floor_add_one (2 * q b)]

theorem clock_eq_of_key {n : Bool → ℤ} {x y : FrameBase τ × LineParam}
    (hx : x ∈ qWindow K n) (hy : y ∈ qWindow K n)
    (e : freeKey K x = freeKey K y) (i : Fin 4) :
    lineCoordinate K.curve (through K x.2) (clock 0 x.1 i) =
    lineCoordinate K.curve (through K x.2) (clock 0 y.1 i) := by
  have line : through K x.2 = through K y.2 :=
    lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
      (axisLine_closed _ _) (axisLine_nonempty _ _) (Prod.mk.inj e).1
  let q := lineCoordinate K.curve (through K x.2)
  have same (b : Bool) : q (start x.1 b) = q (start y.1 b) ∧
      q (start x.1 b + gap 0 x.1 b) = q (start y.1 b + gap 0 y.1 b) := by
    have p : freePair K x b = freePair K y b := by
      cases b
      · exact congrArg (fun z : Data => z.2.2.1) e
      · exact congrArg (fun z : Data => z.2.2.2) e
    unfold freePair increase at p
    rw [← line] at p
    obtain ⟨a,d⟩ := Prod.mk.inj p
    have xx := hx b
    have yy := hy b
    rw [← line] at yy
    have eq : q (start x.1 b) = q (start y.1 b) := by
      refine within K id strictMono_id (fun _ => rfl) (a := q (start x.1 b)) (b := q (start y.1 b)) ?_ ?_ a
      · unfold q; linarith [xx.2,yy.1]
      · unfold q; linarith [yy.2,xx.1]
    refine ⟨eq,?_⟩
    simp only [gap, mul_zero, sub_zero, one_mul, zero_add]
    change q (start x.1 b + (x.1.2 b).val) - q (start x.1 b) =
        q (start y.1 b + (y.1.2 b).val) - q (start y.1 b) at d
    rw [eq] at d
    exact sub_left_inj.mp d
  fin_cases i
  · exact (same false).1
  · exact (same false).2
  · exact (same true).1
  · exact (same true).2

/-- Every time between two readings lies in the set containing the lines. -/
theorem clock_interval {A : Set (FrameBase τ × LineParam)} {n : Bool → ℤ} {P : Set Space}
    (hc : IsCompact A) (conn : IsPreconnected (freeKey K '' A)) (win : A ⊆ qWindow K n)
    (lines : ∀ x ∈ A, through K x.2 ⊆ P)
    (i : Fin 4) (hit : ∀ x ∈ A, vertices K 0 x.1 i ∈ P)
    {u v} (hu : u ∈ A) (hv : v ∈ A) :
    Icc (clock 0 u.1 i) (clock 0 v.1 i) ⊆ K.curve ⁻¹' P := by
  let f := fun x : FrameBase τ × LineParam => clock 0 x.1 i
  have cf : Continuous f := (clock_continuous 0 i).comp continuous_fst
  intro r hr
  let U := freeKey K '' {x ∈ A | f x ≤ r}
  let V := freeKey K '' {x ∈ A | r ≤ f x}
  have cU : IsClosed U := ((hc.inter_right (isClosed_le cf continuous_const)).image
    (freeKey_cont K)).isClosed
  have cV : IsClosed V := ((hc.inter_right (isClosed_le continuous_const cf)).image
    (freeKey_cont K)).isClosed
  have cov : freeKey K '' A ⊆ U ∪ V := by
    rintro _ ⟨x,hx,rfl⟩
    rcases le_total (f x) r with h|h
    · exact Or.inl ⟨x,⟨hx,h⟩,rfl⟩
    exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
  obtain ⟨_,_,⟨x,⟨hx,l⟩,ex⟩,⟨y,⟨hy,h⟩,ey⟩⟩ :=
    isPreconnected_closed_iff.mp conn U V cU cV cov
      ⟨_,mem_image_of_mem _ hu,u,⟨hu,hr.1⟩,rfl⟩
      ⟨_,mem_image_of_mem _ hv,v,⟨hv,hr.2⟩,rfl⟩
  rcases l.eq_or_lt with e|lt
  · rw [← e]
    change K.curve (clock 0 x.1 i) ∈ P
    rw [clock_vertices]
    exact hit x hx
  have q := clock_eq_of_key K (win hx) (win hy) (ex.trans ey.symm) i
  have lift := (lineCoordinate_properties (L := through K x.2) K.continuous
    (axisLine_closed _ _) (axisLine_nonempty _ _)
    (off_axis K _ _ (unit_dir x.2))).2.2.2
  exact lines x hx ((lift (f x) (f y) (lt.trans_le h)).mp q r ⟨l,h⟩)

/-- The same conclusion holds for any closed set containing the lines. -/
theorem active_clock_ends {A : Set (FrameBase τ × LineParam)} {n : Bool → ℤ} {P : Set Space}
    (hc : IsCompact A) (hne : A.Nonempty) (conn : IsPreconnected (freeKey K '' A))
    (win : A ⊆ qWindow K n) (cp : IsClosed P)
    (lines : ∀ x ∈ A, through K x.2 ⊆ P)
    (i : Fin 4) (act : ∀ x ∈ A, vertices K 0 x.1 i ∈ K.activeImage P) :
    ∃ a b : ℝ, ∀ x ∈ A, clock 0 x.1 i ∈ ({a,b} : Set ℝ) := by
  let f := fun x : FrameBase τ × LineParam => clock 0 x.1 i
  have cf : Continuous f := (clock_continuous 0 i).comp continuous_fst
  obtain ⟨u,hu,low⟩ := hc.exists_isMinOn hne cf.continuousOn
  obtain ⟨v,hv,high⟩ := hc.exists_isMaxOn hne cf.continuousOn
  have ac (z) (hz : z ∈ A) : K.curve (f z) ∈ P ∧ f z ∉ interior (K.curve ⁻¹' P) := by
    change f z ∈ (K.curve ⁻¹' P) \ interior (K.curve ⁻¹' P)
    rw [← K.activeTimes_eq cp,← K.curve_mem_activeImage_iff]
    unfold f
    rw [clock_vertices]
    exact act z hz
  have sub := clock_interval K hc conn win lines i
    (fun z hz => K.activeImage_subset cp (act z hz)) hu hv
  refine ⟨f u,f v,fun x hx => ?_⟩
  rcases (show f u ≤ f x from low hx).eq_or_lt with e|l
  · exact Or.inl e.symm
  rcases (show f x ≤ f v from high hx).eq_or_lt with e|h
  · exact Or.inr e
  exact ((ac x hx).2 (interior_maximal (Ioo_subset_Icc_self.trans sub) isOpen_Ioo ⟨l,h⟩)).elim

/-- It suffices to make the lines countable separately over each connected
compact set of keys. -/
theorem small_of_countable_lines {S : Set (FrameBase τ × LineParam)} {n : Bool → ℤ}
    (cs : IsCompact S) (win : S ⊆ qWindow K n)
    (on : ∀ x ∈ S, (∀ k, vertices K 0 x.1 k ∈ through K x.2))
    (few : ∀ A ⊆ S, IsCompact A → A.Nonempty → IsPreconnected (freeKey K '' A) →
      (Prod.fst '' (freeKey K '' A)).Countable) :
    IsTotallyDisconnected (freeKey K '' S) := by
  intro T sub conn x hx y hy
  have ck := freeKey_cont (τ := τ) K
  have c : closure T ⊆ freeKey K '' S := closure_minimal sub (cs.image ck).isClosed
  let A := S ∩ freeKey K ⁻¹' closure T
  have ca : IsCompact A := cs.inter_right (isClosed_closure.preimage ck)
  have im : freeKey K '' A = closure T := by
    unfold A
    rw [image_inter_preimage, inter_eq_self_of_subset_right c]
  have co : IsPreconnected (freeKey K '' A) := im.symm ▸ conn.closure
  have count := few A inter_subset_left ca
    (image_nonempty.mp (im.symm ▸ (show (closure T).Nonempty from ⟨x,subset_closure hx⟩))) co
  have unique := Set.Countable.isTotallyDisconnected count _ Subset.rfl (co.image _ continuous_fst.continuousOn)
  have same {u v} (hu : u ∈ A) (hv : v ∈ A) : through K u.2 = through K v.2 :=
    lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
      (axisLine_closed _ _) (axisLine_nonempty _ _) (unique
        (mem_image_of_mem _ (mem_image_of_mem _ hu)) (mem_image_of_mem _ (mem_image_of_mem _ hv)))
  obtain ⟨u,hu,rfl⟩ := im.symm.subset (subset_closure hx)
  obtain ⟨v,hv,rfl⟩ := im.symm.subset (subset_closure hy)
  let q := lineCoordinate K.curve (through K u.2)
  have lines (z) (hz : z ∈ A) := (same hz hu).subset
  have fixed (i) : q (clock 0 u.1 i) = q (clock 0 v.1 i) := by
    have all {r s} (hr : r ∈ A) (hs : s ∈ A) := clock_interval K ca co (inter_subset_left.trans win) lines i
      (fun z hz => lines z hz (on z hz.1 i)) hr hs
    have eq := (lineCoordinate_properties (L := through K u.2) K.continuous
      (axisLine_closed _ _) (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir u.2))).2.2.2
    rcases lt_trichotomy (clock 0 u.1 i) (clock 0 v.1 i) with lt|e|lt
    · exact (eq _ _ lt).mpr (all hu hv)
    · exact congrArg q e
    exact ((eq _ _ lt).mpr (all hv hu)).symm
  have pair (b : Bool) : freePair K u b = freePair K v b := by
    have read : q (start u.1 b) = q (start v.1 b) ∧
        q (start u.1 b + gap 0 u.1 b) = q (start v.1 b + gap 0 v.1 b) := by
      cases b
      · exact ⟨fixed 0,fixed 1⟩
      exact ⟨fixed 2,fixed 3⟩
    simp only [gap,mul_zero,sub_zero,one_mul,zero_add] at read
    unfold freePair increase
    rw [same hv hu]
    exact Prod.ext (congrArg K.curve read.1) (congrArg₂ (· - ·) read.2 read.1)
  simp only [freeKey,(freeMark_zero K u).mpr (on u hu.1),(freeMark_zero K v).mpr (on v hv.1),
    zero_smul,pair,same hv hu]

/-- Apply the same interval test on each half-turn window of a listed line. -/
theorem listed_lines_cover {L : Set (Set Space)} (cl : L.Countable) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ × LineParam, (∀ k, vertices K 0 x.1 k ∈ through K x.2) →
        through K x.2 ∈ L → freeKey K x ∈ ⋃₀ E := by
  let : Countable L := cl.to_subtype
  let : CompactSpace (Metric.sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let S (p : L × (Bool → ℤ)) := qWindow (τ := τ) K p.2 ∩ {x | freeMark K x = 0} ∩
    {x | (freeKey K x).1 = lineCode p.1.val}
  let f (p) := freeKey K '' S p
  refine ⟨range f,countable_range _,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    have h := freeKey_cont (τ := τ) K
    have c : IsCompact (S p) := (((qWindow_closed K p.2).inter
      (isClosed_eq h.snd.fst.fst continuous_const)).inter (isClosed_eq h.fst continuous_const)).isCompact
    refine ⟨c.image h,small_of_countable_lines K c (n := p.2) (fun _ z => z.1.1)
      (fun x z => (freeMark_zero K x).mp z.1.2) ?_⟩
    intro A sub _ _ _
    apply (countable_singleton (lineCode p.1.val)).mono
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (sub hx).2
  intro x on line
  obtain ⟨n,hx⟩ := qWindow_cover K x
  exact mem_sUnion.mpr ⟨f (⟨_,line⟩,n),mem_range_self _,x,⟨⟨hx,(freeMark_zero K x).mpr on⟩,rfl⟩,rfl⟩

theorem in_plane {P : Set Space} (hp : ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), P = {x | H x = d})
    {X Y : Space} (hx : X ∈ P) (hy : Y ∈ P) : axisLine X (Y-X) ⊆ P := by
  obtain ⟨H,d,rfl⟩ := hp
  change H X = d at hx
  change H Y = d at hy
  intro Z hz
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hz
  change H Z = d
  have e : H Z - H X = 0 := by
    rw [← map_sub,← hr,map_smul,map_sub,hx,hy,sub_self,smul_zero]
  exact (sub_eq_zero.mp e).trans hx

end
end Tame.Ray.Box.Rear
end

/-! ## GridChoice -/
section

/-! One pair of weight functions serves every grid path, with full
selection at its marked levels and one-coordinate avoidance along its edges. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

def GridControl (K : Knot) (hw : 0 < w) (hs : w < 1/2)
    (T : ℕ → Bool → ℝ) (C : Bool → FrameBase τ → ℝ) : Prop :=
  ∀ n i x, growth K hw hs x i * C i x = T n i →
    GoodRear K hw hs x ∧ (CompletedForward K hw hs x → AtMostOne K (vertices K w x))

end
end Tame.Ray.Box
end

/-! ## PlaneSide -/
section

/-!
# Supporting directions in a plane

A lateral coordinate vanishes on the chord. Its nonzero value on
a transverse vector in the plane makes its zero set exact there.
-/
namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section

/-- A plane equation with a choice of transverse vector of unit height. -/
structure PlaneEquation (P : Set Space) where
  H : Space →ₗ[ℝ] ℝ
  d : ℝ
  n : Space
  normalized : H n = 1
  plane : P = {y | H y = d}

theorem plane_equation {K : Knot} (P : Support.planes K) :
    Nonempty (PlaneEquation P.val) := by
  obtain ⟨H,d,_,n,hp,hn,_⟩ := P.property
  exact ⟨⟨H.toLinearMap,d,n,hn,hp⟩⟩

namespace PlaneEquation
variable {P : Set Space} (A : PlaneEquation P)

theorem nonzero : A.H ≠ 0 := fun e => zero_ne_one (by simpa only [e,LinearMap.zero_apply] using A.normalized)

include A in
theorem closed : IsClosed P := by
  rw [A.plane]
  exact isClosed_eq A.H.continuous_of_finiteDimensional continuous_const

theorem diff {X Y : Space} (hx : X ∈ P) (hy : Y ∈ P) : A.H (Y-X) = 0 := by
  rw [A.plane] at hx hy
  rw [map_sub,show A.H X = A.d from hx,show A.H Y = A.d from hy,sub_self]

theorem lateral {X v : Space} (hx : X ∈ P) (hv : A.H v = 0) (nv : v ≠ 0) :
    ∃ F : Space →ₗ[ℝ] ℝ, F v = 0 ∧ (∃ C ∈ P, F (C-X) ≠ 0) ∧
      ∀ y, A.H y = 0 → F y = 0 → y ∈ Submodule.span ℝ {v} := by
  obtain ⟨_,F,_,fv,t,ht,_,ft⟩ := Arc.normal_axes A.nonzero nv hv
  have nt : F t ≠ 0 := ft.trans_ne one_ne_zero
  refine ⟨F.toLinearMap,fv,⟨t+X,?_,?_⟩,fun y => Arc.lateral_zero (X := F.toLinearMap)
    A.nonzero hv nv fv ht nt⟩
  · rw [A.plane] at hx ⊢
    exact (map_add A.H t X).trans (by rw [ht,zero_add]; exact hx)
  rw [add_sub_cancel_right]
  exact nt

end PlaneEquation

/-- A local planar contact admitting a supporting line through X.
The supporting functional must be nonconstant on the plane. -/
def Rear.WeakPlaneSide (K : Knot) (P : Set Space) (X : Space) (t : ℝ) : Prop :=
  ∃ F : Space →ₗ[ℝ] ℝ, F (K.curve t - X) = 0 ∧ (∃ C ∈ P, F (C-X) ≠ 0) ∧
    ∀ᶠ s in 𝓝 t, K.curve s ∈ P ∧ 0 ≤ F (K.curve s - X)

end
end Tame.Ray.Box
end

/-! ## TwoSides -/
section

/-!
# Countably many lines supporting two planar contacts

Choose an increasing coordinate along the chord. Each other coordinate
is affine on the chord as a function of this coordinate. At each contact
the difference from that affine function has a weak sign on a neighborhood.
Two candidate chords with the same signs on a common pair of neighborhoods
would make their affine graphs cross twice. Thus the graphs agree.

-/
namespace Tame.Ray.Box.Rear.Sides
open Set Filter Topology
noncomputable section
variable {K : Knot} {P : Set Space}

def sign (b : Bool) (z : ℝ) := if b then 0 ≤ z else z ≤ 0

/-- A local supporting condition holds with one weak sign for every
linear functional constant on the chord. Its restriction may vanish. -/
theorem transfer (A : PlaneEquation P) {X : Space} {t : ℝ} (hx : X ∈ P)
    (ne : X ≠ K.curve t) (h : WeakPlaneSide K P X t)
    (G : Space →ₗ[ℝ] ℝ) (c : ℝ) (gx : G X = c) (gt : G (K.curve t) = c) :
    ∃ b, ∀ᶠ s in 𝓝 t, sign b (G (K.curve s) - c) := by
  obtain ⟨F,ft,⟨C,hC,nc⟩,near⟩ := h
  let Y := K.curve t - X
  let V := C-X
  have ny : Y ≠ 0 := sub_ne_zero.mpr ne.symm
  have hy : A.H Y = 0 := A.diff hx near.self_of_nhds.1
  have hv : A.H V = 0 := A.diff hx hC
  have gy : G Y = 0 := by unfold Y; rw [map_sub,gt,gx,sub_self]
  let r := G V / F V
  have eq (Z : Space) (hz : A.H Z = 0) : G Z = F Z * r := by
    have span : F V • Z - F Z • V ∈ Submodule.span ℝ {Y} :=
      Arc.lateral_zero (X := F) A.nonzero hy ny ft hv nc
        (by rw [map_sub,map_smul,map_smul,hz,hv,smul_zero,smul_zero,sub_self])
        (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
    obtain ⟨d,e⟩ := Submodule.mem_span_singleton.mp span
    have g := congrArg G e
    rw [map_smul,gy,smul_zero,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at g
    unfold r
    rw [← mul_div_assoc,eq_div_iff nc,mul_comm (G Z)]
    exact sub_eq_zero.mp g.symm
  rcases le_total 0 r with pos|neg
  · refine ⟨true,near.mono fun s hs => ?_⟩
    rw [← gx,← map_sub,eq _ (A.diff hx hs.1)]
    exact mul_nonneg hs.2 pos
  refine ⟨false,near.mono fun s hs => ?_⟩
  rw [← gx,← map_sub,eq _ (A.diff hx hs.1)]
  exact mul_nonpos_of_nonneg_of_nonpos hs.2 neg

def coord (k : Fin 3) : Space →ₗ[ℝ] ℝ where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slope (i k : Fin 3) (X Y : Space) : ℝ := (Y k - X k)/(Y i - X i)
def form (i k : Fin 3) (X Y : Space) := coord k - slope i k X Y • coord i

theorem form_apply (i k : Fin 3) (X Y Z : Space) :
    form i k X Y Z = Z k - slope i k X Y * Z i := rfl

theorem equal (i k : Fin 3) (X Y : Space) (lt : X i < Y i) :
    form i k X Y Y = form i k X Y X := by
  have eq : slope i k X Y * (Y i - X i) = Y k - X k := div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')
  rw [form_apply,form_apply]
  linarith

/-- If two lines on the real axis have the same oriented support tests
on two separated sets, their slopes and intercepts agree. -/
theorem cross {u v : Bool} {m n c d a b x y : ℝ}
    (ab : a < b) (ay : a < y) (xb : x < b) (xy : x < y)
    (ha : sign u ((m*a+c) - (n*a+d))) (hx : sign u ((n*x+d) - (m*x+c)))
    (hb : sign v ((m*b+c) - (n*b+d))) (hy : sign v ((n*y+d) - (m*y+c))) :
    m = n ∧ c = d := by
  have bound {m n c d a b x y : ℝ}
      (ab : a < b) (ay : a < y) (xb : x < b) (xy : x < y)
      (ha : sign u ((m*a+c) - (n*a+d))) (hx : sign u ((n*x+d) - (m*x+c)))
      (hb : sign v ((m*b+c) - (n*b+d))) (hy : sign v ((n*y+d) - (m*y+c))) :
      m ≤ n ∧ (m = n → c ≤ d) := by
    obtain ⟨p,pb,py,hp⟩ : ∃ p, p < b ∧ p < y ∧ n*p+d ≤ m*p+c := by
      cases u
      · exact ⟨x,xb,xy,sub_nonpos.mp hx⟩
      exact ⟨a,ab,ay,sub_nonneg.mp ha⟩
    obtain ⟨q,pq,hq⟩ : ∃ q, p < q ∧ m*q+c ≤ n*q+d := by
      cases v
      · exact ⟨b,pb,sub_nonpos.mp hb⟩
      exact ⟨y,py,sub_nonneg.mp hy⟩
    refine ⟨le_of_not_gt fun h => ?_, fun e => (add_le_add_iff_left _).mp (e ▸ hq : n*q+c ≤ n*q+d)⟩
    linarith only [hp,hq,mul_lt_mul_of_pos_right h (sub_pos.mpr pq)]
  obtain ⟨mn,cd⟩ := bound ab ay xb xy ha hx hb hy
  obtain ⟨nm,dc⟩ := bound xy xb ay ab hx ha hy hb
  have eq := mn.antisymm nm
  exact ⟨eq,(cd eq).antisymm (dc eq.symm)⟩

def Tests (i : Fin 3) (u v : Fin 3 → Bool) (A B X Y : Space) : Prop :=
  A i < Y i ∧ X i < B i ∧ ∀ k,
    sign (u k) (form i k A B X - form i k A B A) ∧
    sign (v k) (form i k A B Y - form i k A B A)

theorem compare {i : Fin 3} {u v : Fin 3 → Bool} {A B X Y : Space}
    (ab : A i < B i) (xy : X i < Y i)
    (h : Tests i u v A B X Y) (g : Tests i u v X Y A B) :
    axisLine A (B-A) = axisLine X (Y-X) := by
  have eq (k) : slope i k A B = slope i k X Y ∧ form i k A B A = form i k X Y X := by
    have a : slope i k A B * A i + form i k A B A = A k := by rw [form_apply]; ring
    have b : slope i k A B * B i + form i k A B A = B k := by
      rw [← equal i k A B ab,form_apply]; ring
    have x : slope i k X Y * X i + form i k X Y X = X k := by rw [form_apply]; ring
    have y : slope i k X Y * Y i + form i k X Y X = Y k := by
      rw [← equal i k X Y xy,form_apply]; ring
    apply cross (u := u k) (v := v k) ab h.1 h.2.1 xy
    · rw [a,← sub_sub,← form_apply]; exact (g.2.2 k).1
    · rw [x,← sub_sub,← form_apply]; exact (h.2.2 k).1
    · rw [b,← sub_sub,← form_apply]; exact (g.2.2 k).2
    · rw [y,← sub_sub,← form_apply]; exact (h.2.2 k).2
  have belong (Z : Space) (hz : ∀ k, form i k X Y Z = form i k X Y X) :
      Z ∈ axisLine A (B-A) := by
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(Z i - A i)/(B i - A i),?_⟩
    ext k
    have e : form i k A B Z = form i k A B A := by
      rw [(eq k).2,← hz k,form_apply,form_apply,(eq k).1]
    rw [form_apply,form_apply] at e
    change (Z i - A i)/(B i - A i) * (B k - A k) = Z k - A k
    calc
      _ = slope i k A B * (Z i - A i) := by unfold slope; ring
      _ = _ := by linarith
  have ne : X ≠ Y := fun e => xy.ne (congrArg (fun z : Space => z i) e)
  exact (chord_line (belong X (fun _ => rfl)) (belong Y (fun k => equal i k X Y xy)) ne).symm

end
end Tame.Ray.Box.Rear.Sides
end

/-! ## OneActive -/
section

/-!
# One cover for pairs of non-straddling contacts

On each piece choose a coordinate increasing from the first position to
the second. An active contact can have only two times over a connected
set of keys. A supporting contact supplies weak signs on the whole piece.
Consequently the same comparison of two chords works for all pairs.
-/
namespace Tame.Ray.Box.Rear
open Set Topology Filter TopologicalSpace Sides
noncomputable section
variable (K : Knot) {τ : ℝ}
    {P : Set Space}

abbrev Contact := Option (Fin 3 → Bool)

/-- An active time needs no supporting signs. -/
def fits (P : Set Space) (i j : Fin 4) (l : Fin 3) (m : Fin 4)
    (u : Contact) (x y : FrameBase τ × LineParam) : Prop :=
  match u with
  | none => vertices K 0 x.1 m ∈ K.activeImage P
  | some b => ∀ k, sign (b k) (form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j)
      (vertices K 0 y.1 m) - form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 x.1 i))

private theorem fits_near (A : PlaneEquation P) {x : FrameBase τ × LineParam} {i j : Fin 4} {l : Fin 3}
    (lt : vertices K 0 x.1 i l < vertices K 0 x.1 j l) (m n : Fin 4)
    (hn : vertices K 0 x.1 n ∈ P) (ne : vertices K 0 x.1 n ≠ vertices K 0 x.1 m)
    (hm : vertices K 0 x.1 m ∈ K.activeImage P ∨ WeakPlaneSide K P (vertices K 0 x.1 n) (clock 0 x.1 m))
    (pair : m = i ∧ n = j ∨ m = j ∧ n = i) :
    ∃ u, ∀ᶠ y in 𝓝 x, fits K P i j l m u x y := by
  rcases hm with active|weak
  · exact ⟨none,Eventually.of_forall fun _ => active⟩
  let F (k) := form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j)
  have same (k) : F k (vertices K 0 x.1 n) = F k (vertices K 0 x.1 i) ∧
      F k (K.curve (clock 0 x.1 m)) = F k (vertices K 0 x.1 i) := by
    rw [clock_vertices]
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨equal _ _ _ _ lt,rfl⟩
    exact ⟨rfl,equal _ _ _ _ lt⟩
  rw [← clock_vertices K 0 x.1 m] at ne
  choose b hb using fun k => transfer A hn ne weak (F k) _ (same k).1 (same k).2
  refine ⟨some b,?_⟩
  filter_upwards [((clock_continuous 0 m).comp (continuous_fst (Y := LineParam))).continuousAt (x := x) |>.eventually
    (eventually_all.mpr hb)] with y hy k
  simpa only [Function.comp_apply,clock_vertices] using hy k

private theorem fits_closed {i j m : Fin 4} {l : Fin 3} (u : Contact)
    {S U : Set (FrameBase τ × LineParam)} (cs : IsClosed S)
    (lt : ∀ x ∈ S, vertices K 0 x.1 i l < vertices K 0 x.1 j l) :
    IsClosed {x ∈ S | ∀ y ∈ U, fits K P i j l m u x y} := by
  have cv (a) : Continuous fun z : FrameBase τ × LineParam => vertices K 0 z.1 a :=
    (continuous_apply a).comp ((vertices_continuous K 0).comp continuous_fst)
  apply isClosed_iff_frequently.mpr
  intro x hx
  have xs := isClosed_iff_frequently.mp cs x (hx.mono fun _ h => h.1)
  refine ⟨xs,fun y hy => ?_⟩
  cases u with
  | none =>
    exact isClosed_iff_frequently.mp ((K.activeImage_compact P).isClosed.preimage (cv m))
      x (hx.mono fun _ h => h.2 y hy)
  | some b =>
    intro k
    have c (a r) : ContinuousAt (fun z : FrameBase τ × LineParam => vertices K 0 z.1 a r) x :=
      ((coord r).continuous_of_finiteDimensional.comp (cv a)).continuousAt
    have sl : ContinuousAt (fun z : FrameBase τ × LineParam =>
        slope l k (vertices K 0 z.1 i) (vertices K 0 z.1 j)) x :=
      ((c j k).sub (c i k)).div ((c j l).sub (c i l)) (sub_ne_zero.mpr (lt x xs).ne')
    have cont : ContinuousAt (fun z : FrameBase τ × LineParam =>
        form l k (vertices K 0 z.1 i) (vertices K 0 z.1 j) (vertices K 0 y.1 m) -
        form l k (vertices K 0 z.1 i) (vertices K 0 z.1 j) (vertices K 0 z.1 i)) x :=
      (continuousAt_const.sub (sl.mul continuousAt_const)).sub
        ((c i k).sub (sl.mul (c i l)))
    have freq := hx.mono fun _ h => h.2 y hy k
    unfold sign at freq ⊢
    by_cases h : b k = true
    · simp only [ite_eq_left h] at freq ⊢
      exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds cont freq
    simp only [ite_eq_right h] at freq ⊢
    exact le_of_tendsto_of_tendsto_of_frequently cont tendsto_const_nhds freq

private theorem contacts_small (A : PlaneEquation P)
    {S : Set (FrameBase τ × LineParam)} {n : Bool → ℤ}
    (cs : IsCompact S) (win : S ⊆ qWindow K n)
    (on : ∀ x ∈ S, ∀ k, vertices K 0 x.1 k ∈ through K x.2)
    {i j : Fin 4} {l : Fin 3} (sep : ∀ x ∈ S, ∀ y ∈ S, vertices K 0 x.1 i l < vertices K 0 y.1 j l)
    (plane : ∀ x ∈ S, vertices K 0 x.1 i ∈ P ∧ vertices K 0 x.1 j ∈ P)
    {u v : Contact} (hi : ∀ x ∈ S, ∀ y ∈ S, fits K P i j l i u x y)
    (hj : ∀ x ∈ S, ∀ y ∈ S, fits K P i j l j v x y) :
    IsTotallyDisconnected (freeKey K '' S) := by
  classical
  have chord (x) (hx : x ∈ S) : axisLine (vertices K 0 x.1 i)
      (vertices K 0 x.1 j - vertices K 0 x.1 i) = through K x.2 :=
    chord_line (on x hx i) (on x hx j) (fun e =>
      (sep x hx x hx).ne (congrArg (fun z : Space => z l) e))
  apply small_of_countable_lines K cs win on
  intro B sub cb ne conn
  have lines (x) (hx : x ∈ B) : through K x.2 ⊆ P := by
    rw [← chord x (sub hx)]
    exact in_plane ⟨A.H,A.d,A.plane⟩ (plane x (sub hx)).1 (plane x (sub hx)).2
  have label (m) (e : ∀ x ∈ S, ∀ y ∈ S, fits K P i j l m none x y) :
      ∃ f : FrameBase τ × LineParam → Bool, ∀ x ∈ B, ∀ y ∈ B, f x = f y → vertices K 0 y.1 m = vertices K 0 x.1 m := by
    obtain ⟨a,b,ends⟩ := active_clock_ends K cb ne conn (sub.trans win) A.closed
      lines m (fun x h => e x (sub h) x (sub h))
    refine ⟨fun x => decide (clock 0 x.1 m = a),fun x hx y hy eq => ?_⟩
    rw [← clock_vertices,← clock_vertices]
    apply congrArg
    have sy : clock 0 x.1 m = a ↔ clock 0 y.1 m = a := by simpa using eq
    by_cases h : clock 0 x.1 m = a
    · exact (sy.mp h).trans h.symm
    exact ((ends y hy).resolve_left (mt sy.mpr h)).trans ((ends x hx).resolve_left h).symm
  have signs (m) {z} (e : ∀ x ∈ S, ∀ y ∈ S, fits K P i j l m z x y)
      (eq : ∀ x ∈ S, ∀ k, form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 x.1 m) =
        form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 x.1 i)) :
      ∃ (b : Fin 3 → Bool) (f : FrameBase τ × LineParam → Bool), ∀ x ∈ B, ∀ y ∈ B, f x = f y → ∀ k,
        sign (b k) (form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 y.1 m) -
          form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 x.1 i)) := by
    cases z with
    | some b => exact ⟨b,fun _ => true,fun x hx y hy _ => e x (sub hx) y (sub hy)⟩
    | none =>
      obtain ⟨f,p⟩ := label m e
      exact ⟨fun _ => true,f,fun x hx y hy fe k =>
        sub_nonneg.mpr (by rw [p x hx y hy fe,eq x (sub hx)])⟩
  obtain ⟨a,f,fa⟩ := signs i hi (fun _ _ _ => rfl)
  obtain ⟨b,g,gb⟩ := signs j hj (fun x hx k => equal _ _ _ _ (sep x hx x hx))
  let L (p : Bool × Bool) := {H | ∃ x ∈ B, (f x,g x) = p ∧ through K x.2 = H}
  have sublines : Prod.fst '' (freeKey K '' B) ⊆ lineCode '' (⋃ p, L p) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,mem_iUnion.mpr ⟨_,x,hx,rfl,rfl⟩,rfl⟩
  refine Set.Countable.mono sublines (Set.Countable.image (countable_iUnion fun p =>
    Set.Subsingleton.countable ?_) _)
  rintro _ ⟨x,hx,rfl,rfl⟩ _ ⟨y,hy,e,rfl⟩
  obtain ⟨ef,eg⟩ := Prod.mk.inj e
  rw [← chord x (sub hx),← chord y (sub hy)]
  have lt (p) (hp : p ∈ B) (q) (hq : q ∈ B) := sep p (sub hp) q (sub hq)
  exact Sides.compare (u := a) (v := b) (lt x hx x hx) (lt y hy y hy)
    ⟨lt x hx y hy,lt y hy x hx,fun k => ⟨fa x hx y hy ef.symm k,gb x hx y hy eg.symm k⟩⟩
    ⟨lt y hy x hx,lt x hx y hy,fun k => ⟨fa y hy x hx ef k,gb y hy x hx eg k⟩⟩


/-- The countable cover works whether neither, one, or both of the two
distinct contacts are active on the plane. -/
theorem contacts_cover :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ × LineParam, (∀ k, vertices K 0 x.1 k ∈ through K x.2) →
        ∀ P ∈ Support.planes K, ∀ i j : Fin 4, vertices K 0 x.1 i ≠ vertices K 0 x.1 j →
          vertices K 0 x.1 i ∈ P → vertices K 0 x.1 j ∈ P →
          (vertices K 0 x.1 i ∈ K.activeImage P ∨ WeakPlaneSide K P (vertices K 0 x.1 j) (clock 0 x.1 i)) →
          (vertices K 0 x.1 j ∈ K.activeImage P ∨ WeakPlaneSide K P (vertices K 0 x.1 i) (clock 0 x.1 j)) →
          freeKey K x ∈ ⋃₀ E := by
  letI : CompactSpace (Metric.sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  letI : Countable (countableBasis (FrameBase τ × LineParam)) := (countable_countableBasis _).to_subtype
  let J := (↥(Support.planes K) × Fin 4 × Fin 4 × Fin 3) ×
    (Bool → ℤ) × Contact × Contact × ↥(countableBasis (FrameBase τ × LineParam))
  let V (x : FrameBase τ × LineParam) := vertices K 0 x.1
  let separated : J → Prop := fun ((_,i,j,l),_,_,_,U) =>
    ∀ x ∈ closure U.val, ∀ y ∈ closure U.val, V x i l < V y j l
  let S : J → Set (FrameBase τ × LineParam) := fun ((p,i,j,l),n,u,v,U) =>
    closure U.val ∩ qWindow K n ∩ {x | freeMark K x = 0} ∩
      {x | V x i ∈ p.val ∧ V x j ∈ p.val} ∩
      {x | ∀ y ∈ closure U.val, fits K p.val i j l i u x y} ∩
      {x | ∀ y ∈ closure U.val, fits K p.val i j l j v x y}
  let D (p : {p : J // separated p}) := freeKey K '' S p.val
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨⟨⟨⟨p,i,j,l⟩,n,u,v,U⟩,sep⟩,rfl⟩
    obtain ⟨A⟩ := plane_equation p
    have cv (a) : Continuous fun x : FrameBase τ × LineParam => V x a :=
      (continuous_apply a).comp ((vertices_continuous K 0).comp continuous_fst)
    have cs : IsCompact (S ((p,i,j,l),n,u,v,U)) := by
      apply IsClosed.isCompact
      refine fits_closed K v (fits_closed K u ?_ ?_) ?_
      · exact ((isClosed_closure.inter (qWindow_closed K n)).inter
          (isClosed_eq ((freeKey_cont K).snd.fst.fst) continuous_const)).inter
          ((A.closed.preimage (cv i)).inter (A.closed.preimage (cv j)))
      · exact fun x h => sep x h.1.1.1 x h.1.1.1
      exact fun x h => sep x h.1.1.1.1 x h.1.1.1.1
    have sub : S ((p,i,j,l),n,u,v,U) ⊆ closure U.val := fun _ h => h.1.1.1.1.1
    refine ⟨cs.image (freeKey_cont K),contacts_small K A cs (n := n)
      (fun _ h => h.1.1.1.1.2) (fun x h => (freeMark_zero K x).mp h.1.1.1.2)
      (i := i) (j := j) (l := l) (fun x hx y hy => sep x (sub hx) y (sub hy))
      (fun _ h => h.1.1.2) (u := u) (v := v)
      (fun _ h y hy => h.1.2 y (sub hy)) (fun _ h y hy => h.2 y (sub hy))⟩
  intro x on P hp i j ne hi hj fi fj
  obtain ⟨A⟩ := plane_equation (K := K) ⟨P,hp⟩
  obtain ⟨n,hn⟩ := qWindow_cover K x
  obtain ⟨l,hl⟩ : ∃ l, V x i l ≠ V x j l := by
    by_contra! e
    exact ne (by ext k; exact e k)
  have cover (i j : Fin 4) (lt : V x i l < V x j l) (ij : V x i ≠ V x j)
      (hi : V x i ∈ P) (hj : V x j ∈ P)
      (fi : V x i ∈ K.activeImage P ∨ WeakPlaneSide K P (V x j) (clock 0 x.1 i))
      (fj : V x j ∈ K.activeImage P ∨ WeakPlaneSide K P (V x i) (clock 0 x.1 j)) :
      freeKey K x ∈ ⋃₀ range D := by
    obtain ⟨u,hu⟩ := fits_near K A lt i j hj ij.symm fi (Or.inl ⟨rfl,rfl⟩)
    obtain ⟨v,hv⟩ := fits_near K A lt j i hi ij fj (Or.inr ⟨rfl,rfl⟩)
    obtain ⟨a,la,al⟩ := exists_between lt
    have cv (m) : Continuous fun z : FrameBase τ × LineParam => V z m l :=
      (coord l).continuous_of_finiteDimensional.comp
        ((continuous_apply m).comp ((vertices_continuous K 0).comp continuous_fst))
    have near := ((cv i).tendsto x).eventually_lt_const la |>.and
      (((cv j).tendsto x).eventually_const_lt al)
    obtain ⟨U,hU,hx,sub⟩ := (isBasis_countableBasis _).exists_closure_subset (near.and (hu.and hv))
    let r : J := ((⟨P,hp⟩,i,j,l),n,u,v,⟨U,hU⟩)
    have sr : separated r := fun _ h _ g => (sub h).1.1.trans (sub g).1.2
    have mem : x ∈ S r :=
      ⟨⟨⟨⟨⟨subset_closure hx,hn⟩,(freeMark_zero K x).mpr on⟩,hi,hj⟩,
        fun _ h => (sub h).2.1⟩,fun _ h => (sub h).2.2⟩
    exact mem_sUnion.mpr ⟨D ⟨r,sr⟩,⟨⟨r,sr⟩,rfl⟩,mem_image_of_mem _ mem⟩
  exact hl.lt_or_gt.elim (fun h => cover i j h ne hi hj fi fj)
    (fun h => cover j i h ne.symm hj hi fj fi)

end
end Tame.Ray.Box.Rear
end

/-! ## Straddling -/
section

/-!
# Simultaneous collinear exclusions

On a listed plane consider any two distinct frame positions on the rear
line. At least one has a planar neighborhood with both strict signs of
every lateral functional arbitrarily close to the contact. All exclusions
use one countable family of compact totally disconnected sets of rear keys.
-/
namespace Tame.Ray.Box.Rear
open Set Topology Filter
noncomputable section

/-- Both sides of the line through X and the given contact are visited
in every neighborhood, with the curve locally in P. -/
def Straddles (K : Knot) (P : Set Space) (X : Space) (t : ℝ) : Prop :=
  t ∈ interior (K.curve ⁻¹' P) ∧
    ∀ F : Space →ₗ[ℝ] ℝ, F (K.curve t-X) = 0 → (∃ C ∈ P, F (C-X) ≠ 0) →
      ∀ U ∈ 𝓝 t, (∃ a ∈ U, K.curve a ∈ P ∧ F (K.curve a-X) < 0) ∧
        ∃ b ∈ U, K.curve b ∈ P ∧ 0 < F (K.curve b-X)

variable {K : Knot} {P : Set Space} {X : Space} {t : ℝ} {τ : ℝ}

theorem Straddles.inactive (h : Straddles K P X t) : K.curve t ∉ K.activeImage P := by
  rw [K.curve_mem_activeImage_iff]
  exact fun a => a.2 h.1

theorem active_or_weak (cp : IsClosed P) (ht : K.curve t ∈ P)
    (fail : ¬ Straddles K P X t) : K.curve t ∈ K.activeImage P ∨ WeakPlaneSide K P X t := by
  by_cases interiorHit : t ∈ interior (K.curve ⁻¹' P)
  · right
    by_contra no
    apply fail
    refine ⟨interiorHit,fun F f c U hu => ?_⟩
    have near : ∀ᶠ s in 𝓝 t, s ∈ U ∧ K.curve s ∈ P :=
      inter_mem hu (mem_interior_iff_mem_nhds.mp interiorHit)
    constructor
    · by_contra! absent
      exact no ⟨F,f,c,near.mono fun a h => ⟨h.2,absent a h.1 h.2⟩⟩
    by_contra! absent
    obtain ⟨C,hC,ne⟩ := c
    exact no ⟨-F,by simp [f],⟨C,hC,neg_ne_zero.mpr ne⟩,near.mono fun b h =>
      ⟨h.2,neg_nonneg.mpr (absent b h.1 h.2)⟩⟩
  left
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq cp]
  exact ⟨ht,interiorHit⟩

structure BoundaryStraddling (K : Knot) {τ : ℝ} (L : Set (Set Space)) (x : FrameBase τ) (l : LineParam) : Prop where
  good : through K l ∉ rationalLines K
  avoids : through K l ∉ L
  crosses : ∀ P ∈ Support.planes K, ∀ i j : Fin 4, vertices K 0 x i ≠ vertices K 0 x j →
    vertices K 0 x i ∈ P → vertices K 0 x j ∈ P →
    Straddles K P (vertices K 0 x j) (clock 0 x i) ∨
      Straddles K P (vertices K 0 x i) (clock 0 x j)

/-- A single cover on physical frames with a prescribed line works at
every width, including the limiting frames with repeated vertices. -/
theorem straddling_cover (K : Knot) {τ : ℝ}
    (L : Set (Set Space)) (cl : L.Countable) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ z : FrameBase τ × LineParam, freeKey K z ∉ ⋃₀ E →
        (∀ k, vertices K 0 z.1 k ∈ through K z.2) → BoundaryStraddling K L z.1 z.2 := by
  obtain ⟨D,cd,sd,d⟩ := listed_lines_cover (τ := τ) K
    (cl.union (show (rationalLines K).Countable from countable_range _))
  obtain ⟨E,ce,se,e⟩ := contacts_cover (τ := τ) K
  refine ⟨D ∪ E,cd.union ce,fun U h => h.elim (sd U) (se U),?_⟩
  intro z miss on
  rw [sUnion_union,mem_union,not_or] at miss
  refine ⟨fun h => miss.1 (d z on (Or.inr h)),fun h => miss.1 (d z on (Or.inl h)),?_⟩
  intro P hp i j ij hi hj
  obtain ⟨A⟩ := plane_equation (K := K) ⟨P,hp⟩
  by_contra! fail
  apply miss.2
  refine e z on P hp i j ij hi hj ?_ ?_
  · rw [← clock_vertices K 0 z.1 i] at hi ⊢
    exact active_or_weak A.closed hi fail.1
  rw [← clock_vertices K 0 z.1 j] at hj ⊢
  exact active_or_weak A.closed hj fail.2

end
end Tame.Ray.Box.Rear
end

/-! ## AllCuts -/
section

/-!
# Common weights across a sequence of trims

A common compact space of physical keys records all widths. The closed
levels avoid the same collinear exceptions on the entire space, so the
avoidance conclusion passes to limits with no gap restriction.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section

variable (K : Knot) {τ w : ℝ}

namespace Rear

/-- Physical keys at the given weighted level, including limits across trims. -/
def PhysicalSlice {W : ℕ → ℝ} (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    (f : ℕ → FrameBase τ → ℝ) (k : Bool) (t : ℝ) : Set Data :=
  closure {d | ∃ a x, growth K (hw a) (hs a) x k * f a x = t ∧
    key K (hw a) (hs a) x = d}

/-- Every collinear physical frame on the closed level has the
straddling property, even at a limit of different trims. -/
def StraddlingOn (τ : ℝ) (J : Set (Set Space)) (U : Set Data) :=
  ∀ (x : FrameBase τ) (l : LineParam), (∀ k, vertices K 0 x k ∈ through K l) →
    freeKey K (x,l) ∈ U → BoundaryStraddling K J x l

theorem StraddlingOn.hit {K : Knot} {J : Set (Set Space)}
    {W : ℕ → ℝ} {hw : ∀ a, 0 < W a} {hs : ∀ a, W a < 1/2}
    {f : ℕ → FrameBase τ → ℝ} {k : Bool} {t : ℝ}
    (s : StraddlingOn K τ J (PhysicalSlice K hw hs f k t))
    {a : ℕ} {x : FrameBase τ} (hit : growth K (hw a) (hs a) x k * f a x = t)
    (on : ∀ j, vertices K (W a) x j ∈ through K (wz K (hw a) (hs a) x)) :
    BoundaryStraddling K J (physicalFrame (hw a) (hs a) x) (wz K (hw a) (hs a) x) := by
  exact s _ _ (by rw [physical_vertices]; exact on)
    (subset_closure ⟨a,x,hit,rfl⟩)

set_option maxHeartbeats 900000 in
/-- A scalar multiplier chosen on the common compact space of physical keys. -/
theorem miss_all (k : Bool) (ht : 0 < τ) (W : ℕ → ℝ)
    (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    {L : ℕ → ℝ} (hL : ∀ n, 0 < L n)
    {ι : ℕ → Type} [∀ a, Countable (ι a)] (S : ∀ a, ι a → Set (FrameBase τ))
    (small : ∀ a i, IsCompact (S a i) ∧ IsTotallyDisconnected (S a i) ∧
      ∀ x ∈ S a i, GoodRear K (hw a) (hs a) x)
    (J : Set (Set Space)) (cj : J.Countable) :
    ∃ C : ℕ → FrameBase τ → ℝ, (∀ a, Continuous (C a)) ∧
      (∀ a d u, C a (topEdge d,u) = C a (bottom d,u)) ∧
      (∀ a x, C a x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ a n x, growth K (hw a) (hs a) x k * C a x = L n →
        ∀ i, x ∉ S a i) ∧
      (∀ a b (x y : FrameBase τ), x.1 = y.1 →
        (∀ i, gap (W a) x i = gap (W b) y i) → C a x = C b y) ∧
      ∀ n, StraddlingOn K τ J (PhysicalSlice K hw hs C k (L n)) := by
  choose E ce size safe using fun a => thin_cover (key_cont K (hw a) (hs a))
    (S a) (fun i => ⟨(small a i).1,(small a i).2.1⟩)
    (fun i b x hx _ hy e => recover K (hw a) (hs a) ht b hx.2 hy.2
      ((small a i).2.2 x hx.1) e)
  obtain ⟨D,cd,sd,cov⟩ := straddling_cover (τ := τ) K J cj
  let T := D ∪ ⋃ a, E a
  have ct : T.Countable := cd.union (countable_iUnion ce)
  have thin : ∀ V ∈ T, IsCompact V ∧ IsTotallyDisconnected V := by
    rintro V (h|h)
    · exact sd V h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact size a V ha
  obtain ⟨B,cb,inside⟩ := physicalKey_compact K τ
  letI : CompactSpace B := isCompact_iff_compactSpace.mp cb
  letI : Countable T := ct.to_subtype
  let π (a : ℕ) (x : FrameBase τ) : B :=
    ⟨key K (hw a) (hs a) x,inside (W a) (hw a) (hs a) x⟩
  have cp (a) : Continuous (π a) :=
    (key_cont K (hw a) (hs a)).subtype_mk _
  let R (v : T) : Set B := Subtype.val ⁻¹' v.val
  have sr (v : T) : IsCompact (R v) ∧ IsTotallyDisconnected (R v) := by
    obtain ⟨compact,disc⟩ := thin _ v.property
    refine ⟨(compact.isClosed.preimage continuous_subtype_val).isCompact,?_⟩
    apply isTotallyDisconnected_of_image continuous_subtype_val.continuousOn Subtype.val_injective
    exact fun _ sub => disc _ (sub.trans (image_preimage_subset _ _))
  obtain ⟨f,bound,avoid⟩ := avoid_levels (fun x : B => readGap k x.val)
    ((readGap_cont k).comp continuous_subtype_val) (L := fun p : ℕ × T => L p.1)
    (fun p => hL p.1) (fun p => R p.2) (fun p => (sr p.2).1) (fun p => (sr p.2).2)
  let P (n : ℕ) := {v : B | readGap k v.val * f v = L n}
  have hit_inside (n a x) (hit : growth K (hw a) (hs a) x k * f (π a x) = L n) :
      π a x ∈ P n := by
    cases k <;> exact hit
  refine ⟨fun a => f ∘ π a,fun a => f.continuous.comp (cp a),?_,fun a x => bound (π a x),?_,?_,?_⟩
  · intro a d u
    apply congrArg f
    exact Subtype.ext (key_seam K (hw a) (hs a) d u)
  · intro a n x hit i h
    obtain ⟨V,hv,hx⟩ := mem_sUnion.mp (safe a i x h)
    exact avoid (n,⟨V,Or.inr (mem_iUnion.mpr ⟨a,hv⟩)⟩) (π a x) hx (hit_inside n a x hit)
  · intro a b x y base gaps
    apply congrArg f
    exact Subtype.ext (physicalKey_eq K (hw a) (hs a) (hw b) (hs b) base gaps)
  intro n x l on lim
  apply cov (x,l) _ on
  intro bad
  obtain ⟨U,hu,hx⟩ := mem_sUnion.mp bad
  have closed : IsClosed (P n) := isClosed_eq
    (((readGap_cont k).comp continuous_subtype_val).mul f.continuous) continuous_const
  have sub : PhysicalSlice K hw hs (fun b => f ∘ π b) k (L n) ⊆ Subtype.val '' P n := by
    apply closure_minimal _ (closed.isCompact.image continuous_subtype_val).isClosed
    rintro _ ⟨b,x,hx,rfl⟩
    exact ⟨π b x,hit_inside n b x hx,rfl⟩
  obtain ⟨v,hv,e⟩ := sub lim
  exact avoid (n,⟨U,Or.inl hu⟩) v (show v.val ∈ U from e.symm ▸ hx) hv

end Rear

end
end Tame.Ray.Box
end

/-! ## AllGrid -/
section

/-! Prescribe countably many level pairs once, with the same weights
whenever two box widths represent the same physical frame. The first
weight cuts each exceptional set at its marked level. The second
weight avoids just these slices. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

set_option maxHeartbeats 1400000 in
theorem choose_all_grid_weights (K : Knot) {τ : ℝ} (ht : 0 < τ) (W : ℕ → ℝ)
    (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    (bad : ¬ OpenPairs K) (T : ℕ → Bool → ℝ) (pos : ∀ n i, 0 < T n i)
    (L : Set (Set Space)) (cl : L.Countable) :
    ∃ C : ℕ → Bool → FrameBase τ → ℝ, (∀ a i, Continuous (C a i)) ∧
      (∀ a i d u, C a i (topEdge d,u) = C a i (bottom d,u)) ∧
      (∀ a i x, C a i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ a x, (∀ i, growth K (hw a) (hs a) x i * C a i x = T a i) →
        Selected K (hw a) (hs a) x) ∧
      (∀ a, GridControl K (hw a) (hs a) T (C a)) ∧
      (∀ a b (x y : FrameBase τ), x.1 = y.1 →
        (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y) ∧
      ∀ n i, Rear.StraddlingOn K τ L (Rear.PhysicalSlice K hw hs (fun b => C b i) i (T n i)) := by
  choose S cs small sel using fun a => selection_pieces (τ := τ) K (hw a) (hs a) bad
  let : ∀ a, Countable (S a) := fun a => (cs a).to_subtype
  choose F smallF thin using fun a (A : S a) => (small a A.val A.property).2
  let R (a : ℕ) (p : S a × ℕ) := F a p.1 p.2
  obtain ⟨f,cf,sf,bf,off,fcompat,fsafe⟩ := Rear.miss_all K true ht W hw hs
    (L := fun n => T n true) (fun n => pos n true) R (fun a p => smallF a p.1 p.2) L cl
  let E (a : ℕ) (p : S a) := p.val ∩
    {x | growth K (hw a) (hs a) x true * f a x = T a true}
  have smallE (a p) : IsCompact (E a p) ∧ IsTotallyDisconnected (E a p) ∧
      ∀ x ∈ E a p, GoodRear K (hw a) (hs a) x := by
    refine ⟨(small a _ p.property).1.inter_right
      (isClosed_eq ((growth_continuous K (hw a) (hs a) true).mul (cf a)) continuous_const),
      thin a p (E a p) inter_subset_left ?_,fun x h on => ((fsafe a).hit h.2 on).good⟩
    exact fun m x h => off a a x h.2 (p,m)
  obtain ⟨g,cg,sg,bg,avoid,gcompat,gsafe⟩ := Rear.miss_all K false ht W hw hs
    (L := fun n => T n false) (fun n => pos n false) E smallE L cl
  let C (a : ℕ) (i : Bool) := if i then f a else g a
  have all (n i) : Rear.StraddlingOn K τ L
      (Rear.PhysicalSlice K hw hs (fun b => C b i) i (T n i)) := by
    cases i
    · exact gsafe n
    exact fsafe n
  refine ⟨C,?_,?_,?_,?_,?_,?_,all⟩
  · intro a i; cases i; exact cg a; exact cf a
  · intro a i; cases i; exact sg a; exact sf a
  · intro a i; cases i; exact bg a; exact bf a
  · intro a x eq
    apply sel a x (fun line => ((fsafe a).hit (eq true) line).good)
    intro A ha h
    exact avoid a a x (eq false) ⟨A,ha⟩ ⟨h,eq true⟩
  case refine_6 =>
    intro a b x y base gaps i
    cases i
    · exact gcompat a b x y base gaps
    exact fcompat a b x y base gaps
  intro a
  intro n i x eq
  have g : GoodRear K (hw a) (hs a) x := fun on => ((all n i).hit (a := a) eq on).good
  refine ⟨g,?_⟩
  intro comp
  intro P hp j k ne hj hk
  have h := ((all n i).hit (a := a) eq comp.on_line).crosses P hp j k
  rw [Rear.physical_vertices] at h
  rcases h (comp.distinct.ne ne) (K.activeImage_subset (listed_closed hp) hj)
      (K.activeImage_subset (listed_closed hp) hk) with left|right
  · have out := left.inactive
    rw [clock_vertices,Rear.physical_vertices] at out
    exact out hj
  have out := right.inactive
  rw [clock_vertices,Rear.physical_vertices] at out
  exact out hk

end
end Tame.Ray.Box
end

/-! ## GridPath -/
section

/-! A path visiting finitely many level pairs along grid lines. -/
namespace Tame.Ray.Box
open Set

/-- Visit a finite list, always keeping one coordinate equal to a listed
coordinate. Each excursion goes from the base point to its target and back. -/
theorem grid_path {lo H : ℝ} {ι : Type} [Fintype ι] (T : ι → (Bool → ℝ)) (hT : ∀ n i, T n i ∈ Icc lo H)
    (m : ι) :
    ∃ G : Time → Bool → ℝ, Continuous G ∧ (∀ u i, G u i ∈ Icc lo H) ∧
      (∀ n, ∃ t : Time, t.val ∈ Ioo (0:ℝ) 1 ∧ G t = T n) ∧ ∀ u, ∃ n i, G u i = T n i := by
  classical
  let Q : Set (Bool → ℝ) := {x | (∀ i, x i ∈ Icc lo H) ∧ ∃ n i, x i = T n i}
  have straight {x y : (Bool → ℝ)} (hx : ∀ i, x i ∈ Icc lo H) (hy : ∀ i, y i ∈ Icc lo H)
      (n : ι) (i : Bool) (ex : x i = T n i) (ey : y i = T n i) :
      range (Path.segment x y) ⊆ Q := by
    rw [Path.range_segment]
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨fun j => convex_Icc lo H (hx j) (hy j) ha hb hab,n,i,?_⟩
    change a * x i + b * y i = T n i
    rw [ex,ey,← add_mul,hab,one_mul]
  have reach (n : ι) : ∃ q : Path (T m) (T n), range q ⊆ Q := by
    let c : (Bool → ℝ) := fun i => if i then T n true else T m false
    have hc : ∀ i, c i ∈ Icc lo H := by
      intro i
      cases i
      · exact hT m false
      · exact hT n true
    refine ⟨(Path.segment (T m) c).trans (Path.segment c (T n)),?_⟩
    rw [Path.trans_range]
    exact union_subset (straight (hT m) hc m false rfl rfl)
      (straight hc (hT n) n true rfl rfl)
  -- The two loops meet at the base level, so even that level
  -- is already visited at an interior time.
  have mid : (1:ℝ)/2 ∈ Ioo 0 1 := ⟨half_pos one_pos,half_lt_self one_pos⟩
  let h : Time := ⟨_,Ioo_subset_Icc_self mid⟩
  have loop (s : Finset ι) : ∃ p : Path (T m) (T m), p h = T m ∧
      range p ⊆ Q ∧ ∀ n ∈ s, T n ∈ range p := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Path.refl (T m),rfl,?_,by simp⟩
      rw [Path.refl_range]
      exact singleton_subset_iff.mpr ⟨hT m,m,false,rfl⟩
    | @insert a s _ ih =>
      obtain ⟨p,_,hp,visit⟩ := ih
      obtain ⟨q,hq⟩ := reach a
      refine ⟨p.trans (q.trans q.symm),?_,?_⟩
      · rw [← Path.extend_apply,Path.extend_trans_of_le_half _ _ (show h.val ≤ 1/2 from le_rfl)]
        change p.extend (2*(1/2)) = _
        rw [mul_one_div_cancel (by norm_num : (2:ℝ) ≠ 0),p.extend_one]
      rw [Path.trans_range,Path.trans_range,Path.symm_range]
      refine ⟨union_subset hp (union_subset hq hq),?_⟩
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact Or.inr (Or.inl q.target_mem_range)
      · exact Or.inl (visit n hn)
  obtain ⟨p,center,hp,visit⟩ := loop Finset.univ
  refine ⟨p,p.continuous,fun u => (hp (mem_range_self u)).1,?_,
    fun u => (hp (mem_range_self u)).2⟩
  intro n
  by_cases e : T n = T m
  · exact ⟨h,mid,center.trans e.symm⟩
  obtain ⟨t,hit⟩ := visit n (Finset.mem_univ n)
  refine ⟨t,⟨lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_⟩,hit⟩
  · intro z
    obtain rfl : t = 0 := Subtype.ext z.symm
    exact e (hit.symm.trans p.source)
  intro z
  obtain rfl : t = 1 := Subtype.ext z
  exact e (hit.symm.trans p.target)

end Tame.Ray.Box
end

/-! ## GridVisit -/
section

/-! At a realized level, a noncollinear frame lies on a listed plane.
A collinear frame already has both required forward hits. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

def GridCases (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : Prop :=
  (¬ CollinearFrame K hw hs x → vertices K w x ∈ Covered K) ∧
    (CollinearFrame K hw hs x → CompletedForward K hw hs x)

theorem grid_cases {x : FrameBase τ} {a b κ : Time} {r s σ c p μ : ℝ} {E : Errors τ}
    (no : ¬ Minor.HasCertificate K) (h : Realized K hw hs σ c p μ κ E x a b r s)
    (ahead : AheadHits K x a b) : GridCases K hw hs x := by
  have f := h.fit
  refine ⟨?_,fun cf => ⟨a,b,f.order,f.width,f.separated,all_on_frame_line f cf,ahead⟩⟩
  intro off
  obtain ⟨P,hp,on⟩ := fitted_plane f no off
  apply covered_iff.mpr
  refine ⟨P,hp,?_⟩
  intro j
  rw [← six_frame K hw hs x a b j]
  exact on _

end
end Tame.Ray.Box
end

/-! ## GlobalVisit -/
section

/-!
A single anchor fixes finitely many possible planes. A finite set of
positive tests can be handled in one sufficiently wide box. Exact transfer
back to each test's own box makes its target closed, independently of
which finite set was used. The compactness argument then fixes all four
section components at once.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot}

def InSection (K : Knot) (P : Set Space) : Set FourPoints :=
  {v | ∀ j, v j ∈ range K.curve ∩ P}

theorem section_compact {P : Set Space} (hp : P ∈ Support.planes K) :
    IsCompact (InSection K P) :=
  isCompact_pi_infinite (fun _ => (knot_compact K).inter_right (listed_closed hp))


end
end Tame.Ray.Box
end

/-! ## SectionLift -/
section

/-!
# Lifting a connected section of the knot

Cut the parameter circle at a point outside the closed section. Taking the
period containing the prescribed lift gives a compact set of representatives
of its component. On that set the knot is injective, so the representatives
form a connected interval. This works for every closed section, including a
plane section with infinitely many components.
-/

namespace Tame.Knot
open Set Topology
noncomputable section

variable (K : Knot) {P : Set Space} {t : ℝ}

/-- Cut at any point outside a closed connected part of the knot. -/
theorem connected_turn {C : Set Space} {a : ℝ} (closed : IsClosed C) (conn : IsPreconnected C)
    (sub : C ⊆ range K.curve) (off : K.curve a ∉ C) :
    IsPreconnected (Icc a (a+1) ∩ K.curve ⁻¹' C) := by
  let D := Icc a (a+1) ∩ K.curve ⁻¹' C
  have emb := Ray.turn_embedding K (closed.preimage K.continuous) (a := a) off
  have im : range (fun x : D => K.curve x) = C :=
    (range_domRestrict K.curve D).trans (Ray.turn_image K sub a)
  have pc : IsPreconnected (univ : Set D) := by
    rw [← emb.isInducing.isPreconnected_image, image_univ, im]
    exact conn
  have h := pc.image Subtype.val continuous_subtype_val.continuousOn
  rwa [image_univ,Subtype.range_val] at h

/-- The spatial component through a point of a closed section is the image
of the parameter component through any chosen lift of that point. -/
theorem section_lift (hP : IsClosed P) (ht : K.curve t ∈ P) :
    connectedComponentIn (range K.curve ∩ P) (K.curve t) =
      K.curve '' connectedComponentIn (K.curve ⁻¹' P) t := by
  let C := connectedComponentIn (range K.curve ∩ P) (K.curve t)
  have sub : C ⊆ range K.curve ∩ P := connectedComponentIn_subset _ _
  have ht' : K.curve t ∈ range K.curve ∩ P := ⟨mem_range_self _,ht⟩
  apply Subset.antisymm
  case h₂ =>
    apply (K.continuous.image_connectedComponentIn_subset
      (show t ∈ K.curve ⁻¹' P from ht)).trans
    exact connectedComponentIn_mono _ (subset_inter (image_subset_range _ _)
      (image_preimage_subset _ _))
  by_cases all : ∀ s, K.curve s ∈ P
  · intro y hy
    obtain ⟨s,rfl⟩ := (sub hy).1
    exact ⟨s,isPreconnected_univ.subset_connectedComponentIn (mem_univ t)
      (fun x _ => all x) (mem_univ s),rfl⟩
  obtain ⟨r,hr⟩ := not_forall.mp all
  obtain ⟨a,⟨l,u⟩,e⟩ := K.periodic.exists_mem_Ioc zero_lt_one r (t-1)
  have off : K.curve a ∉ C := fun h => hr (e.symm ▸ (sub h).2)
  have bt : t ∈ Icc a (a+1) := ⟨by rwa [sub_add_cancel] at u,(sub_lt_iff_lt_add.mp l).le⟩
  let D := Icc a (a+1) ∩ (K.curve ⁻¹' C)
  have closed : IsClosed C := by
    unfold C
    rw [connectedComponentIn_eq_image ht']
    exact ((Ray.knot_compact K).isClosed.inter hP).isClosedMap_subtype_val _
      isClosed_connectedComponent
  have subK : C ⊆ range K.curve := fun _ h => (sub h).1
  have conn := K.connected_turn closed isPreconnected_connectedComponentIn subK off
  have inside : D ⊆ K.curve ⁻¹' P := fun _ h => (sub h.2).2
  have td : t ∈ D := ⟨bt,mem_connectedComponentIn ht'⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := show y ∈ K.curve '' D from (Ray.turn_image K subK a).symm ▸ hy
  exact ⟨u,conn.subset_connectedComponentIn td inside hu,rfl⟩

/-- The lift can be joined to the fixed lift by an entire parameter interval
of the original curve lying in the section. -/
theorem section_interval (hP : IsClosed P) (ht : K.curve t ∈ P) {y : Space}
    (hy : y ∈ connectedComponentIn (range K.curve ∩ P) (K.curve t)) :
    ∃ s, K.curve s = y ∧ ∀ u ∈ uIcc t s, K.curve u ∈ P := by
  rw [K.section_lift hP ht] at hy
  obtain ⟨s,hs,rfl⟩ := hy
  have sub := isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
    (mem_connectedComponentIn (show t ∈ K.curve ⁻¹' P from ht)) hs
  exact ⟨s,rfl,fun _ hu => connectedComponentIn_subset (K.curve ⁻¹' P) t (sub hu)⟩

end
end Tame.Knot
end

/-! ## ShortArcs -/
section

/-!
# A single small-increase bound for two components of a plane section

A zero increase keeps the whole arc in the starting component. If the
endpoints belong to different components this is impossible. If they
belong to the same component it suffices to exclude arcs through one
fixed point outside the plane, since their complements are planar.
Both exclusions use the same compact family of marked arcs.
-/
namespace Tame.Ray.Box
open Set Metric
noncomputable section

variable {K : Knot} {P : Set Space}

/-- Zero increase forces a positive length arc onto its chord, unless
the arc is a whole period, when the increase is one. -/
private theorem positive_through_point (hp : P ∈ Support.planes K)
    (l : LineParam) {t h s : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (a : K.curve t ∈ P) (b : K.curve (t+h) ∈ P)
    (hs : s ∈ Icc t (t+h)) (off : K.curve s ∉ P) : 0 < increase K l t h := by
  have mono := (lineCoordinate_properties K.continuous (axisLine_closed (K.curve l.1) _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))).2.2.1
  have nn : 0 ≤ increase K l t h := sub_nonneg.mpr (mono (le_add_of_nonneg_right hh.1))
  refine nn.lt_of_ne fun zero => ?_
  have pos : 0 < h := hh.1.lt_of_ne fun e => by
    subst h
    rw [add_zero,Icc_self,mem_singleton_iff] at hs
    exact off (hs.symm ▸ a)
  have lt : h < 1 := hh.2.lt_of_ne fun e => by
    rw [increase,e,line_add_one,add_sub_cancel_left] at zero
    exact zero_ne_one zero
  have arc := arc_of_zero pos zero.symm
  have ne := knot_distinct K (lt_add_of_pos_right t pos) (add_lt_add_right lt t)
  have le := le_add_of_nonneg_right (a := t) pos.le
  obtain ⟨H,d,_,_,rfl,_⟩ := hp
  change H (K.curve t) = d at a
  change H (K.curve (t+h)) = d at b
  exact off ((height_on_line (arc t (left_mem_Icc.mpr le)) (arc (t+h) (right_mem_Icc.mpr le))
    ne H.toLinearMap (b.trans a.symm) (arc s hs)).trans a)

theorem short_arcs (hp : P ∈ Support.planes K) {u v : Space}
    (hu : u ∈ range K.curve ∩ P) (hv : v ∈ range K.curve ∩ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : LineParam, ∀ t ∈ Icc (0 : ℝ) 2, ∀ h ∈ Icc (0 : ℝ) 1,
      K.curve t ∈ connectedComponentIn (range K.curve ∩ P) u →
      K.curve (t+h) ∈ connectedComponentIn (range K.curve ∩ P) v →
      increase K l t h < ε →
      ∀ s ∈ Icc t (t+h), K.curve s ∈ connectedComponentIn (range K.curve ∩ P) u := by
  let A := range K.curve ∩ P
  let C := connectedComponentIn A u
  let D := connectedComponentIn A v
  have sub : C ⊆ A := connectedComponentIn_subset _ _
  have sub' : D ⊆ A := connectedComponentIn_subset _ _
  have allIn {t h : ℝ} (le : t ≤ t+h) (a : K.curve t ∈ C)
      (on : ∀ s ∈ Icc t (t+h), K.curve s ∈ P) :
      ∀ s ∈ Icc t (t+h), K.curve s ∈ C := by
    rw [show C = _ from connectedComponentIn_eq a]
    have inc : K.curve '' Icc t (t+h) ⊆ A := by
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨mem_range_self _,on s hs⟩
    exact fun s hs => (isPreconnected_Icc.image _ K.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (left_mem_Icc.mpr le)) inc (mem_image_of_mem _ hs)
  by_cases all : ∀ q, K.curve q ∈ P
  · exact ⟨1,one_pos,fun _ _ _ _ hh a _ _ => allIn (le_add_of_nonneg_right hh.1) a
      (fun s _ => all s)⟩
  obtain ⟨q,off⟩ := not_forall.mp all
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := LineParam × Icc (0:ℝ) 2 × Time × Icc (0:ℝ) 3
  let t : X → ℝ := fun x => x.2.1.val
  let h : X → ℝ := fun x => x.2.2.1.val
  let s : X → ℝ := fun x => x.2.2.2.val
  have ct : Continuous t := continuous_snd.fst.subtype_val
  have ch : Continuous h := continuous_snd.snd.fst.subtype_val
  have cs : Continuous s := continuous_snd.snd.snd.subtype_val
  let B : Set X := {x | K.curve (t x) ∈ C ∧ K.curve (t x + h x) ∈ D ∧
    s x ∈ Icc (t x) (t x + h x) ∧ (C = D → K.curve (s x) = K.curve q)}
  have cl : IsClosed A := (knot_compact K).isClosed.inter (listed_closed hp)
  have compact : IsCompact B := by
    apply IsClosed.isCompact
    have closed : IsClosed {x : X | C = D → K.curve (s x) = K.curve q} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_eq (K.continuous.comp cs) continuous_const
    exact ((Slide.closed_component cl hu).preimage (K.continuous.comp ct)).inter
      (((Slide.closed_component cl hv).preimage (K.continuous.comp (ct.add ch))).inter
        (((isClosed_le ct cs).inter (isClosed_le cs (ct.add ch))).inter closed))
  let f : X → ℝ := fun x => increase K x.1 (t x) (h x)
  have cf : Continuous f := Split.increase_cont continuous_fst ct ch
  have strict (x) (hx : x ∈ B) : 0 < f x := by
    obtain ⟨a,b,hs,bad⟩ := hx
    have hh : h x ∈ Icc (0:ℝ) 1 := x.2.2.1.property
    have le := le_add_of_nonneg_right (a := t x) hh.1
    by_contra no
    have on := allIn le a (fun _ m => by_contra fun out => no
      (positive_through_point hp x.1 hh (sub a).2 (sub' b).2 m out))
    have e : C = D := (connectedComponentIn_eq (on _ (right_mem_Icc.mpr le))).trans
      (connectedComponentIn_eq b).symm
    exact off ((bad e) ▸ (sub (on _ hs)).2)
  obtain ⟨ε,he,low⟩ := compact.exists_forall_le' cf.continuousOn strict
  refine ⟨ε,he,?_⟩
  intro l a ha b hb left right small
  have avoid (y : ℝ) (hy : y ∈ Icc a (a+b)) (bad : C = D → K.curve y = K.curve q) : False := by
    have bound : y ∈ Icc (0:ℝ) 3 := ⟨ha.1.trans hy.1,hy.2.trans ((add_le_add ha.2 hb.2).trans_eq (by norm_num))⟩
    exact small.not_ge (low (l,⟨a,ha⟩,⟨b,hb⟩,⟨y,bound⟩) ⟨left,right,hy,bad⟩)
  have le : a ≤ a+b := le_add_of_nonneg_right hb.1
  have same : C = D := by_contra fun ne => avoid a (left_mem_Icc.mpr le) (fun e => (ne e).elim)
  have endC : K.curve (a+b) ∈ C := same.symm ▸ right
  -- The missing point cuts the other arc. A connected set joining
  -- the endpoints must therefore pass through every intermediate time.
  obtain ⟨y,⟨ay,ya⟩,e⟩ := K.periodic.exists_mem_Ico zero_lt_one q a
  have after : a+b < y := lt_of_not_ge fun h => avoid y ⟨ay,h⟩ (fun _ => e.symm)
  rintro s ⟨ls,rs⟩
  rcases ls.eq_or_lt with rfl|l
  · exact left
  rcases rs.eq_or_lt with e'|r
  · exact e'.symm ▸ endC
  exact (connected_gap K l r after ya isPreconnected_connectedComponentIn
    (sub.trans inter_subset_left) left endC).resolve_right fun hy => off (e.symm ▸ (sub hy).2)

end
end Tame.Ray.Box
end

/-! ## TwoIntervals -/
section

/-! Two fixed intervals in a plane section for a connected family of frames.
The intervals may coincide. The bound for containing the whole intervening
arc is uniform in the choice of box and of frame. -/
namespace Tame.Ray.Box
open Set Topology Filter

def SectionInterval (K : Knot) (P I : Set Space) : Prop :=
  ∃ t : ℝ, K.curve t ∈ P ∧ I = K.curve '' connectedComponentIn (K.curve ⁻¹' P) t ∧
    I = connectedComponentIn (range K.curve ∩ P) (K.curve t) ∧ ¬ I.Subsingleton

namespace SectionInterval
variable {K : Knot} {P J : Set Space}

theorem subset (sj : SectionInterval K P J) : J ⊆ range K.curve ∩ P := by
  obtain ⟨_,_,_,eq,_⟩ := sj
  rw [eq]
  exact connectedComponentIn_subset _ _

theorem on_plane (sj : SectionInterval K P J) {X : Space} (h : X ∈ J) : X ∈ P :=
  (sj.subset h).2

theorem isClosed (sj : SectionInterval K P J) (hp : IsClosed P) : IsClosed J := by
  obtain ⟨_,m,_,eq,_⟩ := sj
  rw [eq]
  exact Slide.closed_component ((knot_compact K).isClosed.inter hp) ⟨mem_range_self _,m⟩

theorem join (sj : SectionInterval K P J) {x : Space} (hz : x ∈ J) :
    J = connectedComponentIn (range K.curve ∩ P) x := by
  obtain ⟨_,_,_,eq,_⟩ := sj
  rw [eq] at hz
  exact eq.trans (connectedComponentIn_eq hz)

theorem inside (sj : SectionInterval K P J) {z s : ℝ} (hz : K.curve z ∈ J)
    (arc : ∀ u ∈ uIcc z s, K.curve u ∈ P) : ∀ u ∈ uIcc z s, K.curve u ∈ J := by
  rw [sj.join hz]
  have pc := isPreconnected_uIcc.image K.curve
    (K.continuous.continuousOn (s := uIcc z s))
  have sub : K.curve '' uIcc z s ⊆ range K.curve ∩ P := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨mem_range_self _,arc u hu⟩
  exact fun _ hu => pc.subset_connectedComponentIn (mem_image_of_mem _ left_mem_uIcc)
    sub (mem_image_of_mem _ hu)

theorem near {t : ℝ} (hi : SectionInterval K P J) (hit : K.curve t ∈ J)
    (h : t ∈ interior (K.curve ⁻¹' P)) : ∀ᶠ e in 𝓝 t, K.curve e ∈ J := by
  obtain ⟨a,b,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp h)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with e he
  exact hi.inside hit (s := e)
    (fun _ h => sub (ordConnected_Ioo.uIcc_subset ht he h)) _ right_mem_uIcc

end SectionInterval

theorem gap_unit {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) (i : Bool) :
    gap w x i ∈ Icc (0:ℝ) 1 := by
  have g := gap_mem hs x i
  exact ⟨hw.le.trans g.1,g.2.trans (sub_le_self _ hw.le)⟩

end Tame.Ray.Box
end

/-! ## Intrexagon.StrictClaim -/
section

/-! # The strict sampling statement for tame knots -/
namespace Tame.Minor

def TameClaim : Prop :=
  ∀ K : Knot, IsTame K → ¬ IsUnknot (Set.range K.curve) → HasCertificate K

end Tame.Minor
end

/-! ## IntervalSquares -/
section

/-!
# Two fixed intervals on the original knot

All levels in the positive open-at-zero square are attained. One plane
and two section intervals are chosen before the lower cutoff, and one
chart works for the whole closed square above any such cutoff.
-/
namespace Tame.Ray.Box
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ}

/-- The arcs from A to U and W to Z are on the given knot, including both
endpoints. I and J may be equal. -/
def WithinIntervals (K : Knot) (w : ℝ) (x : FrameBase τ) (I J : Set Space) : Prop :=
  ∀ i, ∀ t ∈ Icc (start x i) (start x i + gap w x i), K.curve t ∈ (if i then J else I)

end
end Tame.Ray.Box
end

/-! ## StrictSplit -/
section

/-!
# Both ray cutoffs stay inactive near a counted pair

Keep the strict displacement bounds from the compact family argument.
Together with the strict forward bounds they give the affine formulas
on an open neighborhood in the entire test space.
-/

namespace Tame.Ray.Split
open Tame.Model Set Metric Box Filter Topology
noncomputable section
variable {τ ρ σ w : ℝ}

def StrictAt (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (c η p μ : ℝ)
    (κ : Time) (E : Errors τ) (z : TestPoint τ) : Prop :=
  let x := z.1
  let A := first K x.1
  let U := travel K (x.1,offset hw hs x false)
  let W := second K x.1
  let Z := tip K x.1 (offset hw hs x true)
  let r := z.2.2.2.1
  let s := z.2.2.2.2
  dist (sample c A U W Z (1-κ.val) 1 r p μ (E false x r)) (secant K x.1 r) < η ∧
  dist (sample c A U W Z κ.val (-1) s p μ (E true x s)) (secant K x.1 s) < η

variable {K : Knot} {hw : 0 < w} {hs : w < 1/2} {c η p μ : ℝ} {κ : Time}
    {E : Errors τ} {z : TestPoint τ}

/-- The station can vary along with the frame. -/
private theorem eventually_station (ht : 0 < τ) (hc : 0 < c) (he : 0 < η)
    (ce : ∀ i, Continuous (E i).uncurry) (i : Bool) (r : TestPoint τ → ℝ)
    (hr : Continuous r)
    (clear : 2*c < ahead (first K z.1.1) (travel K (z.1.1,offset hw hs z.1 false))
      (second K z.1.1) (direction K z.1.1) (leanU κ i))
    (near : dist (sample c (first K z.1.1) (travel K (z.1.1,offset hw hs z.1 false))
      (second K z.1.1) (tip K z.1.1 (offset hw hs z.1 true))
      (leanU κ i) (side i) (r z) p μ (E i z.1 (r z))) (secant K z.1.1 (r z)) < η) :
    ∀ᶠ y in 𝓝 z, pair K hw hs c η p μ κ E i y.1 (r y) =
      evalFrame (vertices K w y.1) p (nominal c μ κ i (vertices K w y.1) (r y) + E i y.1 (r y)) := by
  have v (j : Fin 4) : Continuous (fun y : TestPoint τ => vertices K w y.1 j) :=
    (continuous_apply j).comp ((vertices_continuous K w).comp continuous_fst)
  have d : Continuous (fun y : TestPoint τ => direction K y.1.1) :=
    (((v 2).sub (v 0)).norm.inv₀ fun y => norm_ne_zero_iff.mpr
      (secant_nonzero K ht y.1.1)).smul ((v 2).sub (v 0))
  have ca := ahead_cont (v 0) (v 1) (v 2) d (continuous_const (y := leanU κ i))
  have cv := sample_cont hc (v 0) (v 1) (v 2) (v 3)
    (continuous_const (y := leanU κ i)) (continuous_const (y := side i)) hr
    (continuous_const (y := p)) (continuous_const (y := μ))
    ((ce i).comp (continuous_fst.prodMk hr))
  have cd := cv.dist ((secant_continuous K ht).comp (continuous_fst.fst.prodMk hr))
  filter_upwards [continuousAt_const.eventually_lt (ca.continuousAt (x := z)) clear,
    (cd.tendsto z).eventually_lt_const near] with y hy hy'
  unfold pair
  refine (exact_change hc he hy.le hy'.le).trans ?_
  cases i
  · simp only [sample, leanU, side, Bool.false_eq_true, ↓reduceIte, model_red]
    rfl
  · simp only [sample, leanU, side, ↓reduceIte, model_blue]
    rfl

theorem StrictAt.eventually_pair (h : StrictAt K hw hs c η p μ κ E z)
    (ht : 0 < τ) (hc : 0 < c) (he : 0 < η) (ce : ∀ i, Continuous (E i).uncurry)
    (R : Realized K hw hs σ c p μ κ E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) :
    ∀ᶠ y in 𝓝 z,
      pair K hw hs c η p μ κ E false y.1 y.2.2.2.1 =
        evalFrame (vertices K w y.1) p
          (nominal c μ κ false (vertices K w y.1) y.2.2.2.1 + E false y.1 y.2.2.2.1) ∧
      pair K hw hs c η p μ κ E true y.1 y.2.2.2.2 =
        evalFrame (vertices K w y.1) p
          (nominal c μ κ true (vertices K w y.1) y.2.2.2.2 + E true y.1 y.2.2.2.2) :=
  (eventually_station (z := z) (κ := κ) (p := p) (μ := μ) ht hc he ce false
    (fun y => y.2.2.2.1) continuous_snd.snd.snd.fst R.clearRed h.1).and
  (eventually_station (z := z) (κ := κ) (p := p) (μ := μ) ht hc he ce true
    (fun y => y.2.2.2.2) continuous_snd.snd.snd.snd R.clearBlue h.2)

end
end Tame.Ray.Split
end

/-! ## SignedCone -/
section

/-!
# Signed displacement columns of a moving frame

The height vector is read in model order V,U,Z,W,A,D. The observations
themselves are recorded in traversal order A,U,V,W,Z,D.
-/
namespace Tame.Ray.Box
open Filter Topology Lift
noncomputable section

/-- Restore the signs of the two equations before mixing the heights. -/
def signedCols (p B D : ℝ) (v y : Model.Point) : Displacement.Columns :=
  fun i => Model.orient i • Model.changed p B D v y i

theorem signedCols_independent {p B D : ℝ} {v y : Model.Point}
    (sec : Model.Sectors (Model.changed p B D v y)) :
    Displacement.Independent (signedCols p B D v y) := by
  intro i j ne
  change area (Model.orient i • Model.changed p B D v y i)
    (Model.orient j • Model.changed p B D v y j) ≠ 0
  rw [area_scaled]
  exact mul_ne_zero (mul_ne_zero (Model.orient_ne _) (Model.orient_ne _)) (sec.ordered.area_ne ne)

theorem signedCols_tendsto (p : ℝ) {α : Type*} {l : Filter α}
    {B D : α → ℝ} {v y : α → Model.Point} {B₀ D₀ : ℝ} {v₀ y₀ : Model.Point}
    (hb : Tendsto B l (𝓝 B₀)) (hd : Tendsto D l (𝓝 D₀))
    (hv : Tendsto v l (𝓝 v₀)) (hy : Tendsto y l (𝓝 y₀))
    (b0 : B₀ ≠ 0) (d0 : D₀ ≠ 0) (i : Fin 6) :
    Tendsto (fun a => signedCols p (B a) (D a) (v a) (y a) i) l
      (𝓝 (signedCols p B₀ D₀ v₀ y₀ i)) := by
  exact tendsto_const_nhds.smul (Model.changed_tendsto p hb hd hv hy b0 d0 i)

/-- Both coordinates of the mixture are the actual signed defects of the
observed points relative to the frame, in units of the displacement scale. -/
theorem signedCols_mix (P : Fin 6 → Space) (H : Space →ₗ[ℝ] ℝ) (d p : ℝ)
    (B D δ : ℝ) (v y : Model.Point) :
    Displacement.mix (signedCols p B D v y)
      (fun i => (H (P (modelToCyclic i)) - d) / δ) =
    ((H (frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace v)) - H (P 2)) / (B * δ),
     (H (frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace y)) - H (P 5)) / (D * δ)) := by
  let h : Fin 6 → ℝ := fun i => (H (P (modelToCyclic i)) - d) / δ
  obtain ⟨r,s⟩ := Model.row_equations p B D v y h
  rw [Model.row_sum] at r s
  change (∑ i, h i * (Model.orient i * (Model.changed p B D v y i).1),
          ∑ i, h i * (Model.orient i * (Model.changed p B D v y i).2)) = _
  rw [r,s]
  have eval (q : Model.Point) : Model.frame p h q =
      (H (frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace q)) - d) / δ := by
    let g := (δ⁻¹ : ℝ) • (H.toAffineMap - AffineMap.const ℝ Space d)
    simp only [Model.frame,h,div_eq_inv_mul _ δ]
    exact frame_functional g (P 0) (P 1) (P 3) (P 4) p q
  simp only [eval,h,← sub_div,sub_sub_sub_cancel_right,← div_mul_eq_div_div]
  rw [mul_comm δ B,mul_comm δ D]
  rfl

end
end Tame.Ray.Box
end

/-! ## ConeActive -/
section

/-!
# Active coefficients of a planar six-contact record

A side available to the displacement cone gives an active point of the
actual curve. Sparsity therefore bounds the support of the cone after
placing the contacts in model order.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

theorem flat_of_inactive {K : Knot} {P : Set Space} {u : ℝ} (hp : IsClosed P)
    (on : K.curve u ∈ P) (off : K.curve u ∉ K.activeImage P) :
    u ∈ interior (K.curve ⁻¹' P) := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp] at off
  exact by_contra fun h => off ⟨on,h⟩

theorem cone_two_active {K : Knot} {t : Fin 6 → ℝ} {P : Set Space}
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (hp : P = {y | H y = d})
    (on : ∀ i, K.curve (t i) ∈ P) (sparse : SparseSix K t P) :
    Displacement.TwoActive
      (fun k => Displacement.upAt (fun s => H (K.curve s) - d) (t (modelToCyclic k)))
      (fun k => Displacement.downAt (fun s => H (K.curve s) - d) (t (modelToCyclic k))) := by
  obtain ⟨i,j,ne,cover⟩ := sparse
  refine ⟨i,j,ne,?_⟩
  intro k side
  apply cover k
  have zero : P = {y | H y - d = 0} := by simp only [hp, sub_eq_zero]
  have hz : H (K.curve (t (modelToCyclic k))) - d = 0 := by
    simpa only [zero, mem_ofPred_eq] using on (modelToCyclic k)
  change K.curve (t (modelToCyclic k)) ∈ K.activeImage P
  rw [zero]
  exact (K.curve_mem_activeImage_zero_iff (h := fun y => H y - d) hz).mpr side

end
end Tame.Ray.Box
end

/-! ## ConeTest -/
section

/-! One level of the two-colour problem. The extra physical displacement
depends only on the four observed points and the station on its own ray. -/
namespace Tame.Ray.Box
open Set Topology Filter Split Lift Model
noncomputable section

structure ConeTest (K : Knot) where
  τ : ℝ
  w : ℝ
  ρ : ℝ
  σ : ℝ
  c : ℝ
  η : ℝ
  p : ℝ
  μ : ℝ
  κ : Time
  hw : 0 < w
  hs : w < 1/2
  ht : 0 < τ
  hc : 0 < c
  he : 0 < η
  E : Errors τ
  ce : ∀ i, Continuous (E i).uncurry
  C : Bool → FrameBase τ → ℝ
  cc : ∀ i, Continuous (C i)
  level : PairLevel

namespace ConeTest
variable {K : Knot} (D : ConeTest K)

def S := RawTest K D.hw D.hs D.ρ D.σ D.c D.η D.p D.μ D.κ D.E D.C D.level
def B := vertices K D.w '' (Prod.fst '' D.S)
def base (z : D.S) : D.B := ⟨vertices K D.w z.val.1,_,⟨_,z.property,rfl⟩,rfl⟩

theorem base_cont : Continuous D.base :=
  ((vertices_continuous K D.w).comp continuous_subtype_val.fst).subtype_mk _

theorem compact : IsCompact D.S :=
  raw_compact K D.ht D.hw D.hs D.ρ D.σ D.hc D.η D.p D.μ D.κ D.E D.ce D.C D.cc D.level

theorem bcompact : IsCompact D.B :=
  (D.compact.image continuous_fst).image (vertices_continuous K D.w)

def value (i : Bool) (z : TestPoint D.τ) := if i then z.2.2.2.2 else z.2.2.2.1

theorem value_cont (i : Bool) : Continuous (D.value i) := by
  cases i
  · exact continuous_snd.snd.snd.fst
  · exact continuous_snd.snd.snd.snd

def scale (i : Bool) (v : FourPoints) (r : ℝ) :=
  station D.c (v 0) (v 1) (v 2) (leanU D.κ i) r

theorem scale_cont (i : Bool) : Continuous (D.scale i).uncurry := by
  have hv (j : Fin 4) : Continuous (fun z : FourPoints × ℝ => z.1 j) :=
    (continuous_apply j).comp continuous_fst
  exact continuous_const.add (continuous_snd.div
    (continuous_const.max (vector_cont (hv 0) (hv 1) (hv 2) continuous_const).norm)
    (fun _ => (lt_of_lt_of_le D.hc (le_max_left _ _)).ne'))

abbrev Field := Bool → FourPoints × ℝ → Space

def moved (F : Field) (ε : ℝ) (i : Bool) (x : FrameBase D.τ) (r : ℝ) :=
  pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x r - ε • F i (vertices K D.w x,r)

def shifted (F : Field) (ε : ℝ) : Set (TestPoint D.τ) :=
  contactSet K D.hw D.hs D.ρ D.σ D.C D.level (D.moved F ε)

theorem hit_window {F : Field} {ε : ℝ} {z : TestPoint D.τ} (hz : z ∈ D.shifted F ε) :
    z ∈ testWindow K D.τ :=
  ⟨mem_univ _,mem_univ _,mem_univ _,hz.2.2.2.1,hz.2.2.2.2.1⟩

def Real (z : TestPoint D.τ) :=
  Realized K D.hw D.hs D.σ D.c D.p D.μ D.κ D.E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def strict (z : TestPoint D.τ) :=
  StrictAt K D.hw D.hs D.c D.η D.p D.μ D.κ D.E z

def distAt (i : Bool) (z : TestPoint D.τ) :=
  D.scale i (vertices K D.w z.1) (D.value i z)

def sample (i : Bool) (z : TestPoint D.τ) :=
  nominal D.c D.μ D.κ i (vertices K D.w z.1) (D.value i z) + D.E i z.1 (D.value i z)

def cols (z : TestPoint D.τ) := signedCols D.p (D.distAt false z) (D.distAt true z)
  (D.sample false z) (D.sample true z)

def time (z : TestPoint D.τ) (k : Fin 6) := timesOf D.hw D.hs z (modelToCyclic k)

def cone (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (z : TestPoint D.τ) (v : ℝ × ℝ) :=
  Displacement.InCone (D.cols z)
    (fun k => Displacement.upAt (fun s => H (K.curve s) - d) (D.time z k))
    (fun k => Displacement.downAt (fun s => H (K.curve s) - d) (D.time z k)) v

structure Regular : Prop where
  real : ∀ z ∈ D.S, D.Real z
  interior : ∀ z ∈ D.S, D.strict z
  sparse : ∀ z ∈ D.S, SparsePlane K (timesOf D.hw D.hs z)
  good : ∀ z ∈ D.S, GoodRear K D.hw D.hs z.1

def target (H : Space →ₗ[ℝ] ℝ) (F : Field) (z : TestPoint D.τ) : ℝ × ℝ :=
  (H (F false (vertices K D.w z.1,D.value false z)) / D.distAt false z,
   H (F true (vertices K D.w z.1,D.value true z)) / D.distAt true z)

end ConeTest
end
end Tame.Ray.Box
end

/-! ## ConeChart -/
section

/-! Reparametrizing the records at a chosen level, including the
displaced records. The four physical points do not move. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot}

theorem replaceField {B : ConeTest K} {z : TestPoint B.τ} {F G : Field} {a b : ℝ}
    (h : z ∈ B.shifted F a)
    (eq : ∀ i r, a • F i (vertices K B.w z.1,r) = b • G i (vertices K B.w z.1,r)) :
    z ∈ B.shifted G b := by
  simpa only [shifted,contactSet,mem_ofPred_eq,moved,eq] using h

@[simp] theorem shifted_zero (D : ConeTest K) (F : Field) : D.shifted F 0 = D.S := by
  simp only [shifted,contactSet,moved,zero_smul,sub_zero,S,RawTest]

structure Chart (D R : ConeTest K) where
  f : TestPoint D.τ → TestPoint R.τ
  cf : Continuous f
  moved : ∀ {F z a}, z ∈ D.shifted F a →
    f z ∈ R.shifted F a ∧ vertices K R.w (f z).1 = vertices K D.w z.1

theorem Chart.original {D R : ConeTest K} (c : Chart D R)
    {z : TestPoint D.τ} (h : z ∈ D.S) :
    c.f z ∈ R.S ∧ vertices K R.w (c.f z).1 = vertices K D.w z.1 := by
  rw [← D.shifted_zero 0] at h
  rw [← R.shifted_zero 0]
  exact c.moved h

theorem Chart.base_subset {D R : ConeTest K} (chart : Chart D R) : D.B ⊆ R.B := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨hit,eq⟩ := chart.original hz
  exact ⟨_,⟨_,hit,rfl⟩,eq⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## Shape -/
section

/-! A model choice that may vary with the prescribed levels. -/
namespace Tame.Ray.Box
open Set Topology Filter Split
noncomputable section

structure Shape where
  p : ℝ
  μ : ℝ
  κ : Time

def Shape.Safe (q : Shape) (a : ℝ) : Prop :=
  q.p ∈ Ioo 0 a ∧ q.p < 1/2 ∧ 0 < q.μ ∧ 2*q.μ < q.p ∧ q.κ.val ∈ Ioo 0 a ∧ q.κ.val < 1/2

structure Schedule (τ : ℝ) where
  q : PairLevel → Shape
  E : PairLevel → Errors τ
  cp : Continuous (fun l => (q l).p)
  cm : Continuous (fun l => (q l).μ)
  ck : Continuous (fun l => (q l).κ)
  cont : ∀ i, Continuous (fun z : PairLevel × FrameBase τ × ℝ => E z.1 i z.2.1 z.2.2)
  seam : ∀ l i d u, E l i (topEdge d,u) = E l i (bottom d,u)

theorem Schedule.ce {τ : ℝ} (f : Schedule τ) (l : PairLevel) (i : Bool) :
    Continuous (f.E l i).uncurry := (f.cont i).comp (continuous_const.prodMk continuous_id)

namespace ConeTest
variable {K : Knot} (D : ConeTest K)

def vary (f : Schedule D.τ) (l : PairLevel) : ConeTest K :=
  {D with level := l, p := (f.q l).p, μ := (f.q l).μ, κ := (f.q l).κ, E := f.E l, ce := f.ce l}

def sweep (f : Schedule D.τ) (L : Time → PairLevel) : Set StageFrame :=
  {q | q.2 ∈ (D.vary f (L q.1)).B}

end ConeTest
end
end Tame.Ray.Box
end

/-! ## ShapePair -/
section

/-!
# Two rays with level-dependent model parameters

The model shape and the error at the current station are both evaluated
at the current path level. The annulus seam keeps that level fixed.
-/
namespace Tame.Ray.Box.ConeTest
open Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem vary_cont (f : Schedule D.τ) {L : Time → PairLevel} (cl : Continuous L) (i : Bool) :
    Continuous (fun x : (Time × FrameBase D.τ) × ℝ =>
      let q := f.q (L x.1.1)
      pair K D.hw D.hs D.c D.η q.p q.μ q.κ (f.E (L x.1.1)) i x.1.2 x.2) := by
  have a : Continuous (fun x : FrameBase D.τ => first K x.1) :=
    K.continuous.comp continuous_fst.fst.subtype_val
  have u : Continuous (fun x : FrameBase D.τ => travel K (x.1,offset D.hw D.hs x false)) :=
    K.continuous.comp (continuous_fst.fst.subtype_val.add (gap_continuous D.w false))
  have b : Continuous (fun x : FrameBase D.τ => second K x.1) :=
    K.continuous.comp (continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val)
  have z : Continuous (fun x : FrameBase D.τ => tip K x.1 (offset D.hw D.hs x true)) :=
    K.continuous.comp ((continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val).add
      (gap_continuous D.w true))
  have d : Continuous (fun x : FrameBase D.τ => direction K x.1) :=
    ((b.sub a).norm.inv₀ fun x => norm_ne_zero_iff.mpr (secant_nonzero K D.ht x.1)).smul (b.sub a)
  have ck : Continuous (fun l => leanU (f.q l).κ i) := by
    cases i
    · exact continuous_const.sub f.ck.subtype_val
    · exact f.ck.subtype_val
  have level : Continuous (fun x : (Time × FrameBase D.τ) × ℝ => L x.1.1) :=
    cl.comp continuous_fst.fst
  exact change_cont D.hc D.η (a.comp continuous_fst.snd) (u.comp continuous_fst.snd)
    (b.comp continuous_fst.snd) (z.comp continuous_fst.snd) (d.comp continuous_fst.snd)
    (ck.comp level) continuous_const continuous_snd (f.cp.comp level) (f.cm.comp level)
    ((f.cont i).comp (level.prodMk (continuous_fst.snd.prodMk continuous_snd)))

end
end Tame.Ray.Box.ConeTest
end

/-! ## PathFields -/
section

/-!
# Time-dependent perturbations along paths of levels

Use one continuous red-blue selector for the entire auxiliary cube.
This keeps the glued ray continuous in path time while allowing the
two component rays to move independently. The face and capture estimates
only involve the original frame coordinates.
-/
namespace Tame.Ray.Box
open Set Metric
noncomputable section
variable (K : Knot) {τ σ : ℝ}

/-- Glue two perturbations with a common auxiliary parameter space. The
weight depends only on the base and the unperturbed secant position. -/
theorem glue_fields {A : Type} [TopologicalSpace A] {ρ : ℝ} (m : Margins K ρ τ σ) :
      ∀ R : Bool → Base τ × A → ℝ → Space, (∀ i, Continuous (R i).uncurry) →
      (∀ i d u, R i (topEdge d,u) = R i (bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.1 t) ≤ σ) →
      ∃ S : Base τ × A → ℝ → Space, Continuous S.uncurry ∧
      (∀ d u, S (topEdge d,u) = S (bottom d,u)) ∧
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (S p t) (secant K p.1 t) ≤ σ) ∧
      ∀ (p : Base τ × A) (a b : Time) (r s : ℝ), (p.1,a) ∈ red τ → (p.1,b) ∈ blue τ →
        r ∈ Icc 0 (lastStation K) → s ∈ Icc 0 (lastStation K) →
        S p r = travel K (p.1,a) → S p s = travel K (p.1,b) →
        R false p r = travel K (p.1,a) ∧ R true p s = travel K (p.1,b) := by
  obtain ⟨F,cF,bounds,pick⟩ := m.selector
  intro R cR eR near
  let w (p : Base τ × A) (r : ℝ) := F (fieldKey K p.1 (secant K p.1 r))
  have cw : Continuous w.uncurry := by
    have g : Continuous (fun p : (Base τ × A) × ℝ => (p.1.1,p.2)) := continuous_fst.fst.prodMk continuous_snd
    have q := (secant_continuous K m.tau_pos).comp g
    have a : Continuous (fun p : (Base τ × A) × ℝ => K.curve p.1.1.1.val) :=
      K.continuous.comp continuous_fst.fst.fst.subtype_val
    have b : Continuous (fun p : (Base τ × A) × ℝ => p.1.1.2.val) := continuous_fst.fst.snd.subtype_val
    simpa only [Function.comp_def,Function.uncurry,w,fieldKey,first] using! cF.comp (a.prodMk (b.prodMk q))
  let S (p : (Base τ × A)) (r : ℝ) := (1-w p r) • R false p r + w p r • R true p r
  have cS : Continuous S.uncurry := by
    have c := (((continuous_const (y := (1:ℝ))).sub cw).smul (cR false)).add (cw.smul (cR true))
    simpa only [Function.uncurry,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,S] using! c
  have eS (d : Icc τ (1-τ)) (u : A) :
      S (topEdge d,u) = S (bottom d,u) := by
    funext r
    have ew : w (topEdge d,u) r = w (bottom d,u) r := by
      change F (first K (topEdge d), d.val, secant K (topEdge d) r) =
        F (first K (bottom d), d.val, secant K (bottom d) r)
      rw [first_periodic, secant_periodic K d]
    simp only [S,ew,eR]
  have close (p : Base τ × A) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
      dist (S p r) (secant K p.1 r) ≤ σ := by
    have hw : w p r ∈ Icc (0 : ℝ) 1 := bounds _
    exact (convex_closedBall (secant K p.1 r) σ)
      (show R false p r ∈ closedBall (secant K p.1 r) σ from near false p r hr)
      (show R true p r ∈ closedBall (secant K p.1 r) σ from near true p r hr)
      (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel _ _)
  refine ⟨S,cS,eS,close,?_⟩
  intro p a b r s ha hb hr hs' hitA hitB
  have le : σ ≤ 2*σ := by rw [two_mul]; exact le_add_of_nonneg_right m.sigma_pos.le
  have er : w p r = 0 := (pick p.1 a b ha hb _).1
    (by rw [← hitA,dist_comm]; exact (close p r hr).trans le)
  have eb : w p s = 1 := (pick p.1 a b ha hb _).2
    (by rw [← hitB,dist_comm]; exact (close p s hs').trans le)
  exact ⟨by simpa [S,er] using hitA,by simpa [S,eb] using hitB⟩

/-- The same width traps the roots of both equations and gives the signs on opposite faces. -/
theorem capture_width (ht : 0 < τ) {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4) :
    ∃ (δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2), Captures K τ lo hi δ ∧
      ∀ p : FrameBase τ, ∀ i : Bool, ∀ c ∈ Icc (3/4 : ℝ) (5/4),
        (p.2 i = 0 → growth K hd hs p i * c < lo) ∧
        (p.2 i = 1 → hi < growth K hd hs p i * c) := by
  obtain ⟨δ,hd,hs,sign⟩ := gap_faces K pos small
  have boundsAt {v : ℝ} (hv : 0 < v) (hv' : v < 1/2) (x : FrameBase τ) (i : Bool)
      (c : ℝ) (hc : c ∈ Icc (3/4 : ℝ) (5/4)) :
      (gap v x i ≤ δ → growth K hv hv' x i * c < lo) ∧
      (1-δ ≤ gap v x i → hi < growth K hv hv' x i * c) := by
    have h := gap_mem hv' x i
    exact sign (wz K hv hv' x) _ (start_mem ht x i) (gap v x i)
      ⟨hv.le.trans h.1,h.2.trans (sub_le_self _ hv.le)⟩ c hc
  refine ⟨δ,hd,hs,?_,?_⟩
  · intro v hv hv' x i c hc level
    have u := boundsAt hv hv' x i c hc
    exact ⟨(lt_of_not_ge (fun h => (u.1 h).not_ge level.1)).le,
      (lt_of_not_ge (fun h => (u.2 h).not_ge level.2)).le⟩
  intro p i c hc
  have u := boundsAt hd hs p i c hc
  exact ⟨fun e => u.1 (by simp [gap,e]), fun e => u.2 (by simp [gap,e]; linarith)⟩

end
end Tame.Ray.Box
end

/-! ## ShapeAdjusted -/
section

/-! The perturbation depends on time, the physical vertices and
the station. In particular it already agrees across the seam. -/
namespace Tame.Ray.Box.ConeTest
open Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev FrameField := Bool → StageFrame × ℝ → Space

def observed (G : FrameField) (u : Time) : Field :=
  fun i y => G i ((u,y.1),y.2)

def AdjustedMoves (f : Schedule D.τ) (L : Time → PairLevel) : Prop :=
  ∀ G : FrameField, (∀ i, Continuous (G i)) →
    (∀ i (u : Time) (x : FrameBase D.τ), ∀ r ∈ Icc 0 (lastStation K),
      ‖G i ((u,vertices K D.w x),r)‖ ≤ D.η) →
    ∀ Q : StageFrame → ℝ, Continuous Q →
    (∀ v, Q (0,v) < 0) → (∀ v, 0 < Q (1,v)) →
    ∃ (u : Time) (z : TestPoint D.τ),
      z ∈ (D.vary f (L u)).shifted (observed G u) 1 ∧ Q (u,vertices K D.w z.1) = 0

/-- Apply simultaneous contacts directly on the path cube. Its third face equation
is the requested scalar test on the physical frame. -/
theorem adjusted_moves (m : Margins K D.ρ D.τ D.σ)
    (hits : HitsAt K (Option Bool) D.ρ D.τ D.σ) (spare : D.η + 2*D.η ≤ D.σ)
    (eC : ∀ i d u, D.C i (topEdge d,u) = D.C i (bottom d,u))
    (f : Schedule D.τ) (L : Time → PairLevel) (cl : Continuous L)
    (signs : ∀ p : FrameBase D.τ, ∀ i u,
      (p.2 i = 0 → growth K D.hw D.hs p i * D.C i p < L u i) ∧
      (p.2 i = 1 → L u i < growth K D.hw D.hs p i * D.C i p)) :
    D.AdjustedMoves f L := by
  intro G cg small Q cq neg posQ
  have cp : Continuous (dropTime (τ := D.τ)) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (some i)).comp continuous_snd)
  have ct : Continuous (pathTime (τ := D.τ)) := (continuous_apply none).comp continuous_snd
  let frame (z : PathCube D.τ) : StageFrame := (pathTime z,vertices K D.w (dropTime z))
  have cf : Continuous frame := ct.prodMk ((vertices_continuous K D.w).comp cp)
  let eqn : Option Bool → PathCube D.τ → ℝ
    | none => fun z => Q (frame z)
    | some i => fun z =>
      growth K D.hw D.hs (dropTime z) i * D.C i (dropTime z) - L (pathTime z) i
  have ce : ∀ i, Continuous (eqn i)
    | none => cq.comp cf
    | some i => (((growth_continuous K D.hw D.hs i).mul (D.cc i)).comp cp).sub
        ((continuous_apply i).comp (cl.comp ct))
  have periodic (i d u) : eqn i (topEdge d,u) = eqn i (bottom d,u) := by
    cases i <;> simp only [eqn,frame,dropTime,pathTime,vertices_seam,growth_seam,eC]
  have faces (i : Option Bool) (z : PathCube D.τ) :
      (z.2 i = 0 → eqn i z < 0) ∧ (z.2 i = 1 → 0 < eqn i z) := by
    cases i with
    | none =>
      change (z.2 none = 0 → Q (z.2 none,_) < 0) ∧ (z.2 none = 1 → 0 < Q (z.2 none,_))
      exact ⟨fun h => by rw [h]; exact neg _, fun h => by rw [h]; exact posQ _⟩
    | some i =>
      obtain ⟨l,r⟩ := signs (dropTime z) i (pathTime z)
      exact ⟨fun h => sub_neg.mpr (l h), fun h => sub_pos.mpr (r h)⟩
  let R (i : Bool) (z : PathCube D.τ) :=
    (D.vary f (L (pathTime z))).moved (observed G (pathTime z)) 1 i (dropTime z)
  have cr (i) : Continuous (R i).uncurry :=
    ((D.vary_cont f cl i).comp (((ct.prodMk cp).comp continuous_fst).prodMk continuous_snd)).sub
      ((continuous_const_smul (1:ℝ)).comp ((cg i).comp
        ((cf.comp continuous_fst).prodMk continuous_snd)))
  have seam (i d u) : R i (topEdge d,u) = R i (bottom d,u) := by
    funext r
    simp only [R,moved,vary,observed,dropTime,pathTime,vertices_seam]
    rw [pair_periodic K D.hw D.hs _ _ _ _ D.c D.η (f.seam (L (u none)))]
  have bound (i : Bool) (z : PathCube D.τ) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
      dist (R i z r) (secant K z.1 r) ≤ D.σ := by
    let q := f.q (L (pathTime z))
    let y := pair K D.hw D.hs D.c D.η q.p q.μ q.κ (f.E (L (pathTime z))) i (dropTime z) r
    have baseClose : dist y (secant K z.1 r) ≤ 2*D.η := by
      unfold y pair secant
      exact close D.he _ _ _ _ _ _ _ _ _ _ _
    apply (dist_triangle _ y _).trans
    refine (add_le_add ?_ baseClose).trans spare
    change dist (y - (1:ℝ) • G i (frame z,r)) y ≤ D.η
    rw [dist_comm,dist_eq_norm,sub_sub_cancel,one_smul]
    exact small i (pathTime z) (dropTime z) r hr
  obtain ⟨T,cT,eT,nT,pick⟩ := glue_fields K m R cr seam bound
  obtain ⟨z,a,b,r,s,zeros,redA,blueB,hr,hs,ha,hb,rest⟩ :=
    hits T cT eT nT eqn ce periodic (fun i z => (faces i z).1) (fun i z => (faces i z).2)
  obtain ⟨redHit,blueHit⟩ := pick z a b r s redA blueB hr hs ha hb
  obtain ⟨gap,apart⟩ := m.separate z.1 a b r s redA blueB
    (by rw [← ha]; exact nT z r hr) (by rw [← hb]; exact nT z s hs)
  exact ⟨pathTime z,(dropTime z,a,b,r,s),
    ⟨fun i => sub_eq_zero.mp (zeros (some i)),gap,apart,hr,hs,redHit,blueHit,rest⟩,zeros none⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## ShapeBounds -/
section

/-! An admissible model and its open error budget. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

def Certified (K : Knot) (τ ρ c : ℝ) (q : Shape) (η : ℝ) : Prop :=
  ∀ (z : Base τ) (h : Time) (r s : ℝ),
    r ∈ Icc 0 (lastStation K) → s ∈ Icc 0 (lastStation K) →
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r →
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) z s →
    ∀ e f : Model.Point, ‖e‖ < η → ‖f‖ < η →
    let b := station c (first K z) (travel K (z,h)) (second K z) (1-q.κ.val) r
    let d := station c (first K z) (travel K (z,h)) (second K z) q.κ.val s
    1 < b ∧ 1 < d ∧ Model.Sectors (Model.changed q.p b d
      (Model.V q.μ q.κ.val b + e) (Model.D q.μ q.κ.val d + f))

def Budget (K : Knot) {τ : ℝ} (E : Errors τ) (ν : ℝ) : Prop :=
  ∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν

end
end Tame.Ray.Box
end

/-! ## ShapeCertificate -/
section

/-! The progress cutoff puts the stations in a fixed compact interval
above one. Choose the bound on shape parameters before choosing the
shape, then take a separate positive perturbation allowance for each. -/
namespace Tame.Ray.Box
open Set Split Model Metric

theorem certified_shapes (K : Knot) {τ ρ c ε : ℝ}
    (ht : 0 < τ) (hrho : 0 < ρ) (hc : 0 < c) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ε ∧ ∃ tol : Shape → ℝ,
      ∀ q, q.Safe a → 0 < tol q ∧ tol q ≤ ε ∧ Certified K τ ρ c q (tol q) := by
  let l := 1 + ρ / max c (diam (range K.curve))
  let u := 1 + lastStation K / c
  have hl : 1 < l := lt_add_of_pos_right _ (div_pos hrho (hc.trans_le (le_max_left _ _)))
  have hf := (bounds_frac hl).1
  let a := min ε (frac l / 8)
  refine ⟨a,lt_min he (by linarith),min_le_left _ _,?_⟩
  have per (q : Shape) : ∃ δ : ℝ, q.Safe a →
      0 < δ ∧ δ ≤ ε ∧ Certified K τ ρ c q δ := by
    by_cases safe : q.Safe a
    · obtain ⟨hp,ps,hm,mp,hk,_⟩ := safe
      have bound (b : ℝ) (lb : l ≤ b) : 4 * q.κ.val < frac b := by
        have small : q.κ.val < frac l / 8 := hk.2.trans_le (min_le_right _ _)
        apply lt_of_lt_of_le (show 4 * q.κ.val < frac l by linarith)
        unfold frac
        rw [div_le_div_iff₀ (by linarith : 0 < l) (by linarith : 0 < b)]
        linarith
      obtain ⟨η,hη,good⟩ := uniform_stability hp.1 (by linarith) hm mp (by linarith) hk.1
        (Icc l u ×ˢ Icc l u) (isCompact_Icc.prod isCompact_Icc)
        (fun v hv => ⟨hl.trans_le hv.1.1,hl.trans_le hv.2.1,bound _ hv.1.1,bound _ hv.2.1⟩)
      refine ⟨min ε η,fun _ => ⟨lt_min he hη,min_le_left _ _,?_⟩⟩
      intro z h r s hr hs g t e f ne nf
      have hb := station_interval K ht hc z h (k := 1-q.κ.val)
        ⟨sub_nonneg.mpr q.κ.property.2,sub_le_self _ q.κ.property.1⟩ hr g
      have hd := station_interval K ht hc z h q.κ.property hs t
      refine ⟨hl.trans_le hb.1,hl.trans_le hd.1,?_⟩
      apply good (_,_) ⟨hb,hd⟩ (e,f)
      rw [dist_zero_right, Prod.norm_def]
      exact (max_lt ne nf).trans_le (min_le_right _ _)
    exact ⟨ε,fun h => (safe h).elim⟩
  choose tol htol using per
  exact ⟨tol,htol⟩

end Tame.Ray.Box
end

/-! ## Retrim -/
section

/-!
# Comparing gap coordinates at two widths

Re-express both gaps in the coordinates of a fixed box. Clamping gives a
continuous map on the whole incoming box. Where both physical gaps fit in
the fixed box, this map preserves the four vertices and every raw equation
provided the multipliers and perturbations agree at the two records.
-/

namespace Tame.Ray.Box
open Set
noncomputable section

variable {τ w : ℝ}

/-- The initial parameter and the separation of the two basepoints stay fixed. -/
def retrim (_hs : w < 1/2) (v : ℝ) (x : FrameBase τ) : FrameBase τ :=
  (x.1, fun i => projIcc 0 1 zero_le_one ((gap v x i - w) / (1-2*w)))

theorem retrim_continuous (hs : w < 1/2) (v : ℝ) :
    Continuous (retrim (τ := τ) hs v) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    continuous_projIcc.comp (((gap_continuous v i).sub continuous_const).div_const _))

theorem retrim_seam (hs : w < 1/2) (v : ℝ) (d : Icc τ (1-τ)) (u : Bool → Time) :
    ∃ u', retrim hs v (topEdge d,u) = (topEdge d,u') ∧
      retrim hs v (bottom d,u) = (bottom d,u') :=
  ⟨(retrim hs v (topEdge d,u)).2,rfl,rfl⟩

theorem retrim_gap (hs : w < 1/2) {v : ℝ} {x : FrameBase τ}
    (mem : ∀ i, gap v x i ∈ Icc w (1-w)) (i : Bool) :
    gap w (retrim hs v x) i = gap v x i := by
  have pos : 0 < 1 - 2*w := by linarith
  have bounds : (gap v x i - w) / (1 - 2*w) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (mem i).1) pos.le,
      (div_le_iff₀ pos).mpr (by linarith [(mem i).2])⟩
  change w + (1 - 2*w) * (projIcc 0 1 zero_le_one ((gap v x i - w) / (1-2*w))).val =
    gap v x i
  rw [projIcc_of_mem _ bounds]
  dsimp
  rw [mul_div_cancel₀ _ pos.ne', add_sub_cancel]

theorem retrim_vertices (K : Knot) (hs : w < 1/2) {v : ℝ} {x : FrameBase τ}
    (mem : ∀ i, gap v x i ∈ Icc w (1-w)) :
    vertices K w (retrim hs v x) = vertices K v x := by
  unfold vertices
  rw [retrim_gap hs mem,retrim_gap hs mem]
  rfl

theorem retrim_growth (K : Knot) (hw : 0 < w) (hs : w < 1/2) {v : ℝ}
    (hv : 0 < v) (hv' : v < 1/2) {x : FrameBase τ}
    (mem : ∀ i, gap v x i ∈ Icc w (1-w)) (i : Bool) :
    growth K hw hs (retrim hs v x) i = growth K hv hv' x i := by
  have same : chord K w (retrim hs v x) = chord K v x := by
    unfold chord
    rw [retrim_gap hs mem]
    rfl
  unfold growth increase
  rw [wz_line,wz_line,same,retrim_gap hs mem]
  rfl

end
end Tame.Ray.Box
end

/-! ## ConeRetrim -/
section

/-! Transfer the original and the perturbed equations to a box that
captures the chosen level. Equality of perturbations is needed only on
the level set. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section

theorem chart_retrim {K : Knot} {τ w v σ c p μ ρ δ lo H : ℝ}
    {κ : Time} {E E' : Errors τ} {C C' : Bool → FrameBase τ → ℝ} {l : PairLevel}
    {hw : 0 < w} {hs : w < 1/2} {hv : 0 < v} {ht' : v < 1/2} {ht : 0 < τ}
    {hc : 0 < c} {he : 0 < δ} {ce : ∀ i, Continuous (E i).uncurry}
    {ce' : ∀ i, Continuous (E' i).uncurry} {cc : ∀ i, Continuous (C i)}
    {cc' : ∀ i, Continuous (C' i)}
    (cap : Captures K τ lo H w) (hl : l ∈ levelsIn lo H)
    (bc : ∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4))
    (compat : ∀ (x y : FrameBase τ), x.1 = y.1 →
      (∀ i, gap v x i = gap w y i) → ∀ i, C i x = C' i y)
    (ee : ∀ i x r, E i x r = E' i (retrim hs v x) r) :
    Nonempty (Chart (K := K)
      ⟨τ,v,ρ,σ,c,δ,p,μ,κ,hv,ht',ht,hc,he,E,ce,C,cc,l⟩
      ⟨τ,w,ρ,σ,c,δ,p,μ,κ,hw,hs,ht,hc,he,E',ce',C',cc',l⟩) := by
  let D : ConeTest K := ⟨τ,v,ρ,σ,c,δ,p,μ,κ,hv,ht',ht,hc,he,E,ce,C,cc,l⟩
  let R : ConeTest K := ⟨τ,w,ρ,σ,c,δ,p,μ,κ,hw,hs,ht,hc,he,E',ce',C',cc',l⟩
  let f (z : TestPoint τ) := (retrim hs v z.1,z.2)
  have cf : Continuous f :=
    ((retrim_continuous hs v).comp continuous_fst).prodMk continuous_snd
  refine ⟨f,cf,?_⟩
  rintro F z t ⟨levels,gaps,apart,hr,hS,red,blue,pr,ps⟩
  have mem (i) : gap v z.1 i ∈ Icc w (1-w) := by
    apply cap hv ht' z.1 i _ (bc i z.1)
    rw [levels i]
    exact hl i
  have sc (i) := compat z.1 (retrim hs v z.1) rfl (fun j => (retrim_gap hs mem j).symm) i
  refine ⟨?_,retrim_vertices K hs mem⟩
  have off (i) : offset hw hs (retrim hs v z.1) i = offset hv ht' z.1 i :=
    Subtype.ext (retrim_gap hs mem i)
  have same (i r) : R.moved F t i (f z).1 r = D.moved F t i z.1 r := by
    simp only [moved,R,D,f,pair]
    rw [off,off,← ee,retrim_vertices K hs mem]
    rfl
  refine ⟨?_,gaps,apart,hr,hS,(same false _).trans red,(same true _).trans blue,pr,ps⟩
  intro i
  exact (congrArg₂ (· * ·) (retrim_growth K hw hs hv ht' mem i) (sc i).symm).trans (levels i)

end
end Tame.Ray.Box.ConeTest
end

/-! ## ConeColumns -/
section

/-!
# Continuity and independence of the signed columns

The two station factors are strictly greater than one at a realized
record. Thus the divisions in the signed columns are continuous there.
-/
namespace Tame.Ray.Box.ConeTest
open Split
noncomputable section

variable {K : Knot} (D : ConeTest K)

theorem time_cont (i : Fin 6) : Continuous (fun z => D.time z i) :=
  (continuous_apply (modelToCyclic i)).comp (timesOf_cont D.hw D.hs)

theorem distAt_cont (i : Bool) : Continuous (D.distAt i) :=
  by
    have h := (D.scale_cont i).comp
      (((vertices_continuous K D.w).comp continuous_fst).prodMk (D.value_cont i))
    simpa only [distAt,Function.comp_def,Function.uncurry] using! h

theorem sample_cont (i : Bool) : Continuous (D.sample i) :=
  ((continuous_nominal D.hc D.μ D.κ i).comp
    (((vertices_continuous K D.w).comp continuous_fst).prodMk (D.value_cont i))).add
      ((D.ce i).comp (continuous_fst.prodMk (D.value_cont i)))

theorem cols_cont_at {z : TestPoint D.τ} (r : D.Real z) (i : Fin 6) :
    ContinuousAt (fun y => D.cols y i) z :=
  signedCols_tendsto D.p ((D.distAt_cont false).tendsto z) ((D.distAt_cont true).tendsto z)
    ((D.sample_cont false).tendsto z) ((D.sample_cont true).tendsto z)
    (zero_lt_one.trans r.fit.beyondRed).ne' (zero_lt_one.trans r.fit.beyondBlue).ne' i

theorem cols_independent {z : TestPoint D.τ} (r : D.Real z) :
    Displacement.Independent (D.cols z) :=
  signedCols_independent r.fit.sectors

end
end Tame.Ray.Box.ConeTest
end

/-! ## UniversalCone -/
section

/-! Universality with independent station arguments on the entire
closed station interval of the knot. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev Station (K : Knot) := ↥(Icc (0 : ℝ) (lastStation K))

def stationOf (i : Bool) (z : D.S) : Station K :=
  ⟨D.value i z.val,by
    obtain ⟨_,_,_,r,s,_⟩ := z.property
    cases i
    · exact r
    · exact s⟩

/-- The component, supporting plane and equation are fixed before
either continuous station field is chosen. All records over the
component lie in the plane and obey the two-active-points bound. -/
def Universal (b : D.B) (P : Set Space) (A : PlaneEquation P) : Prop :=
  (∀ z : D.S, D.base z ∈ connectedComponent b →
    (∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P) ∧
    SparseSix K (timesOf D.hw D.hs z.val) P) ∧
  ∀ g : Bool → ↥(connectedComponent b) × Station K → ℝ, (∀ i, Continuous (g i)) →
    ∃ z : D.S, ∃ hb : D.base z ∈ connectedComponent b,
      D.cone A.H A.d z.val (g false (⟨D.base z,hb⟩,D.stationOf false z),
                            g true (⟨D.base z,hb⟩,D.stationOf true z))

end
end Tame.Ray.Box.ConeTest
end

/-! ## JointData -/
section

/-! Data needed for continuation between different positive scales. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

structure Marked {K : Knot} (D : ConeTest K) : Prop where
  reg : D.Regular
  one : ∀ z ∈ D.S, CollinearFrame K D.hw D.hs z.1 → AtMostOne K (vertices K D.w z.1)
  bc : ∀ i x, D.C i x ∈ Icc (3/4 : ℝ) (5/4)

structure Series {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K) : Prop where
  marked : ∀ n, Marked (R n)
  levels : ∀ n, (R n).level = T n
  common : ∀ n, (R n).τ = (R 0).τ ∧ (R n).σ = (R 0).σ ∧ (R n).ρ = (R 0).ρ ∧
    (R n).c = (R 0).c ∧ (R n).η = (R 0).η
  pos : (R 0).τ < 1/4 ∧ 0 < (R 0).σ ∧ 0 < (R 0).ρ ∧ 0 < (R 0).p ∧
    0 < (R 0).μ ∧ (R 0).κ.val ∈ Ioo (0:ℝ) (1/2)

end
end Tame.Ray.Box
end

/-! ## ShapeBlend -/
section

/-! Interpolate the shapes and errors with the same weights as the
slice fields. A single cutoff keeps errors only where the interpolation
locally agrees with one complete prescription. -/
namespace Tame.Ray.Box
open Set Topology Split
noncomputable section

private theorem Budget.smul {τ a b : ℝ} {E : Errors τ} {K : Knot}
    (h : Budget K E a) (m : b ∈ Icc (0 : ℝ) 1) : Budget K (b • E) a := by
  intro i x r hr
  simp only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg m.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) m.2) (h i x r hr)

/-- Set the error to zero outside a closed neighborhood, keeping them exact on the marks. -/
private theorem weight {A U : Set PairLevel} (ac : IsClosed A) (u : U ∈ 𝓝ˢ A) :
    ∃ w : C(PairLevel,ℝ), EqOn w 1 A ∧ EqOn w 0 Uᶜ ∧ ∀ l, w l ∈ Icc 0 1 := by
  obtain ⟨w,e,h,l⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := U)).isClosed_compl ac
    (disjoint_compl_left_iff_subset.mpr (subset_interior_iff_mem_nhdsSet.mpr u))
  exact ⟨w,h,e.mono (compl_subset_compl.mpr interior_subset),l⟩

theorem blend_shapes {τ a : ℝ} (T : ℕ → PairLevel) (inj : Function.Injective T)
    (s : Finset ℕ) (q : ℕ → Shape) (safe : ∀ n, (q n).Safe a) (E : ℕ → Errors τ)
    (ce : ∀ n i, Continuous (E n i).uncurry)
    (se : ∀ n i d u, E n i (topEdge d,u) = E n i (bottom d,u))
    {K : Knot} {tol : Shape → ℝ} (pos : ∀ q : Shape, q.Safe a → 0 < tol q)
    (be : ∀ n, Budget K (E n) (tol (q n))) :
    ∃ f : Schedule τ, (∀ n ∈ s, f.q (T n) = q n ∧ f.E (T n) = E n) ∧
      ∀ l, (f.q l).Safe a ∧ Budget K (f.E l) (tol (f.q l)) := by
  let X := T '' (s : Set ℕ)
  have fin : X.Finite := s.finite_toSet.image T
  let _ : Finite X := fin.to_subtype
  let tag (x : X) := Function.invFun T x.val
  obtain ⟨S,w,mem,c,p,u,near⟩ := ConeTest.tag_weights fin.isCompact tag
    (fun _ => isOpen_discrete _) 0
  let avg (z : ℕ → ℝ) (l : PairLevel) := ∑ i ∈ S, w i l • z i
  have ac (z) : Continuous (avg z) :=
    continuous_finsetSum _ fun i _ => (c i).smul continuous_const
  have ok (l) (z : ℕ → ℝ) {I : Set ℝ} (h : Convex ℝ I) (m : ∀ i, z i ∈ I) :
      avg z l ∈ I := h.sum_mem (fun i _ => p l i) (u l) (fun i _ => m i)
  let Q (l) : Shape :=
    ⟨avg (fun i => (q i).p) l,avg (fun i => (q i).μ) l,
      ⟨avg (fun i => (q i).κ.val) l,ok l _ (convex_Icc 0 1) (fun i => (q i).κ.property)⟩⟩
  have good (l) : (Q l).Safe a := by
    refine ⟨ok l _ (convex_Ioo _ _) (fun i => (safe i).1),
      ok l (fun i => (q i).p) (convex_Iio (1/2)) (fun i => mem_Iio.mpr (safe i).2.1),
      ok l (fun i => (q i).μ) (convex_Ioi 0) (fun i => (safe i).2.2.1),?_,
      ok l _ (convex_Ioo _ _) (fun i => (safe i).2.2.2.2.1),
      ok l (fun i => (q i).κ.val) (convex_Iio (1/2)) (fun i => mem_Iio.mpr (safe i).2.2.2.2.2)⟩
    have d := ok l (fun i => (q i).p-2*(q i).μ) (convex_Ioi 0)
      (fun i => sub_pos.mpr (safe i).2.2.2.1)
    simpa only [mem_Ioi,Q,avg,mul_sub,Finset.sum_sub_distrib,sub_pos,
      smul_eq_mul,mul_left_comm _ (2:ℝ),← Finset.mul_sum] using d
  let B (l) : Errors τ := fun j x r => ∑ i ∈ S, w i l • E i j x r
  have agree (x : X) : ∀ᶠ l in 𝓝 x.val, Q l = q (tag x) ∧ B l = E (tag x) := by
    filter_upwards [near x] with l h
    constructor
    · simp [Q,avg,h,mem]
    funext j y r
    simp [B,h,ite_smul,mem]
  let U := {l | ∃ i, Q l = q i ∧ B l = E i}
  have nh : U ∈ 𝓝ˢ X := mem_nhdsSet_iff_forall.mpr fun x hx =>
    (agree ⟨x,hx⟩).mono fun _ e => ⟨_,e⟩
  obtain ⟨g,on,off,b⟩ := weight fin.isClosed nh
  let f : Schedule τ := {
    q := Q
    E l := g l • B l
    cp := ac _
    cm := ac _
    ck := (ac _).subtype_mk _
    cont j := (g.continuous.comp continuous_fst).smul
      (continuous_finsetSum _ fun i _ =>
        ((c i).comp continuous_fst).smul ((ce i j).comp continuous_snd))
    seam l i d u := by simp only [Pi.smul_apply,B,se] }
  refine ⟨f,?_,fun l => ⟨good l,?_⟩⟩
  · intro i hi
    have m : T i ∈ X := mem_image_of_mem _ hi
    have e := (agree ⟨T i,m⟩).self_of_nhds
    simpa only [f,on m,Pi.one_apply,one_smul,tag,Function.leftInverse_invFun inj i] using e
  by_cases a : l ∈ U
  · obtain ⟨i,q',e⟩ := a
    dsimp only [f]
    rw [q',e]
    exact (be i).smul (b l)
  dsimp only [f]
  rw [show g l = 0 from off a,zero_smul]
  exact fun _ _ _ _ => by simpa using pos _ (good l)

end
end Tame.Ray.Box
end

/-! ## ShapePatch -/
section

/-! A common box for finitely many tests with different model shapes.
At each interpolated level the error is either zero or a contraction of a
single prescribed error with exactly the same shape. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

set_option maxHeartbeats 1200000 in
theorem shape_patch {K : Knot} {τ σ c ρ δ a H : ℝ}
    (ht : 0 < τ) (hc : 0 < c) (he : 0 < δ)
    (tol : Shape → ℝ) (pos : ∀ q : Shape, q.Safe a → 0 < tol q)
    (q : ℕ → Shape) (safe : ∀ n, (q n).Safe a)
    (T : ℕ → PairLevel) (inj : Function.Injective T) (lo W : ℕ → ℝ)
    (hw : ∀ n, 0 < W n) (hs : ∀ n, W n < 1/2)
    (cap : ∀ n, Captures K τ (lo n) H (W n))
    (hl : ∀ n, T n ∈ levelsIn (lo n) H)
    (C : ℕ → Bool → FrameBase τ → ℝ) (cc : ∀ n i, Continuous (C n i))
    (bc : ∀ n i x, C n i x ∈ Icc (3/4 : ℝ) (5/4))
    (compat : ∀ a b (x y : FrameBase τ), x.1 = y.1 →
      (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y)
    (E : ℕ → Errors τ) (ce : ∀ n i, Continuous (E n i).uncurry)
    (se : ∀ n i d u, E n i (topEdge d,u) = E n i (bottom d,u))
    (be : ∀ n, Budget K (E n) (tol (q n))) :
    let R := fun n => (⟨τ,W n,ρ,σ,c,δ,(q n).p,(q n).μ,(q n).κ,hw n,hs n,ht,hc,he,
      E n,ce n,C n,cc n,T n⟩ : ConeTest K)
    ∀ s : Finset ℕ, s.Nonempty → ∃ (k : ℕ) (f : Schedule τ),
      (∀ l, (f.q l).Safe a ∧ Budget K (f.E l) (tol (f.q l))) ∧
      let D := R k
      (∀ n : s, T n ∈ levelsIn (lo k) H) ∧
      ∀ n : s, Nonempty (ConeTest.Chart (D.vary f (T n)) (R n)) := by
  intro R s ne
  obtain ⟨k,_,least⟩ := s.exists_min_image lo ne
  have bounds (n : s) : T n ∈ levelsIn (lo k) H :=
    fun i => ⟨(least _ n.property).trans (hl n i).1,(hl n i).2⟩
  let A : ℕ → Errors τ := fun n i x => E n i (retrim (hs n) (W k) x)
  have ca (n i) : Continuous (A n i).uncurry :=
    (ce n i).comp (((retrim_continuous (hs n) (W k)).comp continuous_fst).prodMk continuous_snd)
  have sa (n i d u) : A n i (topEdge d,u) = A n i (bottom d,u) := by
    obtain ⟨u',a,b⟩ := retrim_seam (hs n) (W k) d u
    unfold A
    rw [a,b,se]
  obtain ⟨f,patch,budget⟩ := blend_shapes T inj s q safe A ca sa pos
    (fun n i x r hr => be n i _ r hr)
  refine ⟨k,f,budget,?_⟩
  intro D
  refine ⟨bounds,?_⟩
  intro n
  unfold ConeTest.vary D R
  rw [(patch n n.property).1]
  apply ConeTest.chart_retrim (cap n) (hl n) (bc k) (compat k n)
  intro i x r
  rw [(patch n n.property).2]

end
end Tame.Ray.Box
end

/-! ## ConeSeries -/
section

/-! Countably many positive tests without a common positive lower
bound. Each level may have its own arbitrarily small error budget.
Only finitely many prescribed errors are interpolated at any one time. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

def ArbitrarilySmall (T : ℕ → PairLevel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i, T n i < ε

structure Controlled {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K)
    (budget : ℕ → ℝ) (L : Set (Set Space)) : Prop extends Series T R where
  errors : ∀ n i x, ∀ r ∈ Icc 0 (lastStation K), ‖(R n).E i x r‖ < budget n
  boundary : ∀ n (x : FrameBase (R 0).τ) (l : LineParam), (∀ k, vertices K 0 x k ∈ through K l) →
    Rear.freeKey K (x,l) ∈ closure {d | ∃ j, ∃ y : FrameBase (R j).τ,
      growth K (R j).hw (R j).hs y true * (R j).C true y = T n true ∧
      Rear.key K (R j).hw (R j).hs y = d} →
    Rear.BoundaryStraddling K L x l
  radius_bound : (R 0).η ≤ (R 0).σ / 4
  blue_margin : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ z : (R i).S,
    ε ≤ timesOf (R i).hw (R i).hs z.val 5 - timesOf (R i).hw (R i).hs z.val 4

end
end Tame.Ray.Box
end

/-! ## ConeArc -/
section

/-!
# Section intervals determined by a connected family of frames

Project the family onto one component per endpoint. Arbitrarily small
increases force the components of each color to agree. Once the two
intervals are known, the arc bound uses only their endpoints.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K} (series : Series T R)

include series in
theorem Series.growth_small {a : ℝ} (ha : 0 < a) (n : ℕ) (z : (R n).S) (i : Bool)
    (low : T n i < a/2) : growth K (R n).hw (R n).hs z.val.1 i < a := by
  have e := z.property.1 i
  rw [series.levels n] at e
  by_contra! ge
  apply low.not_ge
  rw [div_eq_mul_one_div,← e]
  exact mul_le_mul ge ((by norm_num : (1:ℝ)/2 ≤ 3/4).trans
    ((series.marked n).bc _ _).1) (by norm_num) (ha.le.trans ge)

include series in
theorem Series.sections (tiny : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i, T n i < ε)
    {P : Set Space} (hp : P ∈ Support.planes K)
    {B : Set FourPoints} (sub : B ⊆ InSection K P) (conn : IsConnected B)
    (hits : ∀ n, (B ∩ (R n).B).Nonempty) :
    ∃ I J : Set Space, SectionInterval K P I ∧ SectionInterval K P J ∧
      ∀ v ∈ B, v 0 ∈ I ∧ v 1 ∈ I ∧ v 2 ∈ J ∧ v 3 ∈ J := by
  obtain ⟨_,h₀,_,⟨z₀,_,rfl⟩,rfl⟩ := hits 0
  let p := vertices K (R 0).w z₀.1
  let A := range K.curve ∩ P
  let D (j : Fin 4) := connectedComponentIn A (p j)
  have fixed (j : Fin 4) (v : FourPoints) (hv : v ∈ B) : v j ∈ D j := by
    have pc := conn.2.image _ (continuous_apply j).continuousOn
    exact pc.subset_connectedComponentIn (mem_image_of_mem _ h₀)
      (by rintro _ ⟨x,hx,rfl⟩; exact sub hx j) (mem_image_of_mem _ hv)
  have pair (i : Bool) (j k : Fin 4)
      (left : ∀ n (x : FrameBase (R n).τ), vertices K (R n).w x j = K.curve (start x i))
      (right : ∀ n (x : FrameBase (R n).τ), vertices K (R n).w x k =
        K.curve (start x i + gap (R n).w x i)) :
      SectionInterval K P (D j) ∧ D j = D k := by
    have eq : D j = D k := by
      by_contra ne
      obtain ⟨a,ha,low⟩ := short_arcs hp (sub h₀ j) (sub h₀ k)
      obtain ⟨n,hn⟩ := tiny (a/2) (half_pos ha)
      obtain ⟨_,hx,_,⟨z,hz,rfl⟩,rfl⟩ := hits n
      have mem : K.curve (start z.1 i + gap (R n).w z.1 i) ∈ D k := (right n z.1) ▸ fixed k _ hx
      have arc := low _ _ (start_mem (R n).ht z.1 i) _ (gap_unit (R n).hw (R n).hs z.1 i)
        ((left n z.1) ▸ fixed j _ hx) mem (series.growth_small ha n ⟨z,hz⟩ i (hn i))
      have end' := arc _ (right_mem_Icc.mpr
        (le_add_of_nonneg_right (gap_unit (R n).hw (R n).hs z.1 i).1))
      exact ne ((connectedComponentIn_eq end').trans (connectedComponentIn_eq mem).symm)
    refine ⟨?_,eq⟩
    have e : p j = K.curve (start z₀.1 i) := left 0 _
    have mem : K.curve (start z₀.1 i) ∈ P := e ▸ (sub h₀ j).2
    have same : D j = connectedComponentIn A (K.curve (start z₀.1 i)) := by rw [← e]
    refine ⟨_,mem,same.trans (K.section_lift (listed_closed hp) mem),same,?_⟩
    intro one
    have h : p j = p k := one (fixed j _ h₀) (eq.symm ▸ fixed k _ h₀)
    have g := gap_mem (R 0).hs z₀.1 i
    exact knot_distinct K (lt_add_of_pos_right _ ((R 0).hw.trans_le g.1))
      (add_lt_add_right (g.2.trans_lt (sub_lt_self _ (R 0).hw)) _)
      (e.symm.trans (h.trans (right 0 _)))
  obtain ⟨si,u⟩ := pair false 0 1 (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨sj,v⟩ := pair true 2 3 (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨_,_,si,sj,fun _ h =>
    ⟨fixed 0 _ h,u.symm ▸ fixed 1 _ h,fixed 2 _ h,v.symm ▸ fixed 3 _ h⟩⟩

include series in
theorem Series.arcs {P I J : Set Space} (hp : P ∈ Support.planes K)
    (si : SectionInterval K P I) (sj : SectionInterval K P J) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n, (∀ i, T n i < ε) → ∀ z : (R n).S,
      let v := ((R n).base z).val
      v 0 ∈ I ∧ v 1 ∈ I ∧ v 2 ∈ J ∧ v 3 ∈ J → WithinIntervals K (R n).w z.val.1 I J := by
  have bound (i : Bool) : ∃ a : ℝ, 0 < a ∧ ∀ n, T n i < a → ∀ z : (R n).S,
      let x := z.val.1
      let S := if i then J else I
      K.curve (start x i) ∈ S → K.curve (start x i + gap (R n).w x i) ∈ S →
      ∀ t ∈ Icc (start x i) (start x i + gap (R n).w x i), K.curve t ∈ S := by
    have s : SectionInterval K P (if i then J else I) := by split <;> assumption
    obtain ⟨t,ht,_,e,_⟩ := s
    obtain ⟨a,ha,h⟩ := short_arcs hp (show K.curve t ∈ range K.curve ∩ P from
      ⟨mem_range_self _,ht⟩) (v := K.curve t) ⟨mem_range_self _,ht⟩
    rw [← e] at h
    exact ⟨a/2,half_pos ha,fun n low z l r => h _ _ (start_mem (R n).ht _ i)
      _ (gap_unit (R n).hw (R n).hs _ i) l r (series.growth_small ha n z i low)⟩
  obtain ⟨a,ha,u⟩ := bound false
  obtain ⟨b,hb,v⟩ := bound true
  refine ⟨min a b,lt_min ha hb,?_⟩
  rintro n low z _ ⟨l,r,p,q⟩ i
  cases i
  · exact u n ((low false).trans_le (min_le_left _ _)) z l r
  exact v n ((low true).trans_le (min_le_right _ _)) z p q

end
end Tame.Ray.Box
end

/-! ## ShapeLimit -/
section

/-! Compactness and limiting records when the model parameters, errors and
physical fields vary together along a path of levels. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ) {L : Time → PairLevel}

set_option maxHeartbeats 1200000 in
theorem adjusted_closed (cl : Continuous L) (H : ℝ → FrameField)
    (ch : ∀ i, Continuous (fun x : ℝ × StageFrame × ℝ => H x.1 i x.2)) :
    IsClosed {y : ℝ × Time × TestPoint D.τ |
      y.2.2 ∈ (D.vary f (L y.2.1)).shifted (observed (H y.1) y.2.1) 1} := by
  let Y := ℝ × Time × TestPoint D.τ
  apply contact_closed K D.ht D.hw D.hs D.ρ D.σ D.C D.cc
    (z := fun y : Y => y.2.2) continuous_snd.snd
    (L := fun y : Y => L y.2.1) (cl.comp continuous_snd.fst)
    (R := fun y : Y => (D.vary f (L y.2.1)).moved (observed (H y.1) y.2.1) 1)
  intro i r hr
  have cp : Continuous (fun y : Y => (y.2.1,vertices K D.w y.2.2.1)) :=
    continuous_snd.fst.prodMk ((vertices_continuous K D.w).comp continuous_snd.snd.fst)
  exact ((D.vary_cont f cl i).comp
    ((continuous_snd.fst.prodMk continuous_snd.snd.fst).prodMk hr)).sub
    ((continuous_const (y := (1:ℝ))).smul ((ch i).comp (continuous_fst.prodMk (cp.prodMk hr))))

def adjustedWindow : Set (Time × TestPoint D.τ) := univ ×ˢ testWindow K D.τ

theorem compact_adjustedWindow : IsCompact D.adjustedWindow :=
  isCompact_univ.prod (compact_testWindow K D.τ)

theorem sweep_compact (cl : Continuous L) : IsCompact (D.sweep f L) := by
  let A := {y : Time × TestPoint D.τ | y.2 ∈ (D.vary f (L y.1)).S}
  have closed : IsClosed A := by
    have h := (D.adjusted_closed f cl (fun _ => 0) (fun _ => continuous_const)).preimage
      (show Continuous (fun y : Time × TestPoint D.τ => ((0:ℝ), y)) from
        continuous_const.prodMk continuous_id)
    simpa only [A,preimage_ofPred_eq,shifted,moved,observed,Pi.zero_apply,smul_zero,sub_zero,S,RawTest,
      contactSet] using h
  have ca : IsCompact A := by
    apply D.compact_adjustedWindow.of_isClosed_subset closed
    intro y hy
    exact ⟨mem_univ _,mem_univ _,mem_univ _,mem_univ _,hy.2.2.2.1,hy.2.2.2.2.1⟩
  have cp : Continuous (projectTest K (τ := D.τ) D.w) :=
    continuous_fst.prodMk ((vertices_continuous K D.w).comp continuous_snd.fst)
  have eq : D.sweep f L = projectTest K D.w '' A := by
    ext ⟨u,v⟩
    constructor
    · change v ∈ (D.vary f (L u)).B → _
      rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨(u,z),hz,rfl⟩
    · rintro ⟨⟨t,z⟩,hz,h⟩
      change (t,vertices K D.w z.1) = (u,v) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨z.1,⟨z,hz,rfl⟩,rfl⟩
  rw [eq]
  exact ca.image cp

end
end Tame.Ray.Box.ConeTest
end

/-! ## PinnedCone -/
section

/-! One supporting plane and two section intervals for the entire
sequence of universal components, with a common height convention. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

structure PinnedCone {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K)
    (P I J : Set Space) (b : ∀ n, (R n).B) : Prop where
  listed : P ∈ Support.planes K
  left : SectionInterval K P I
  right : SectionInterval K P J
  universal : ∀ n, ∀ A : PlaneEquation P, (R n).Universal (b n) P A
  ends : ∀ n, ∀ v ∈ connectedComponent (b n),
    v.val 0 ∈ I ∧ v.val 1 ∈ I ∧ v.val 2 ∈ J ∧ v.val 3 ∈ J

end
end Tame.Ray.Box
end

/-! ## ConeArray -/
section

/-!
# A countable array of pairs of positive levels

The rear level stays fixed along each row. The front level decreases
to zero along the row, and both levels decrease to zero on the diagonal.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

def rate (H : ℝ) (n : ℕ) := H / ((n : ℝ) + 1)

def arrayLevels (H : ℝ) (n : ℕ) (i : Bool) :=
  if i then rate H (Nat.unpair n).1 else rate H (Nat.unpair n).2

@[simp] theorem arrayLevels_first (H : ℝ) (m k : ℕ) :
    arrayLevels H (Nat.pair m k) false = rate H k := by
  simp [arrayLevels]

@[simp] theorem arrayLevels_second (H : ℝ) (m k : ℕ) :
    arrayLevels H (Nat.pair m k) true = rate H m := by
  simp [arrayLevels]

theorem rate_pos {H : ℝ} (h : 0 < H) (n : ℕ) : 0 < rate H n :=
  div_pos h (by positivity)

theorem rate_tendsto (H : ℝ) : Tendsto (rate H) atTop (𝓝 0) := by
  simpa only [rate, ← mul_div_assoc, mul_one, mul_zero] using!
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul H

theorem array_injective {H : ℝ} (h : 0 < H) : Function.Injective (arrayLevels H) := by
  have anti : StrictAnti (rate H) := by
    intro m k mk
    exact div_lt_div_of_pos_left h (by positivity) (add_lt_add_left (by exact_mod_cast mk) _)
  intro m n eq
  have e : Nat.unpair m = Nat.unpair n :=
    Prod.ext (anti.injective (congrFun eq true)) (anti.injective (congrFun eq false))
  rw [← Nat.pair_unpair m, ← Nat.pair_unpair n, e]

theorem array_inside {H : ℝ} (h : 0 < H) : ∀ n i, arrayLevels H n i ∈ Ioc 0 H := by
  have mem (k : ℕ) : rate H k ∈ Ioc 0 H :=
    ⟨rate_pos h k, div_le_self h.le (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  intro n i
  cases i <;> exact mem _

theorem array_tiny {H : ℝ} (h : 0 < H) : ArbitrarilySmall (arrayLevels H) := by
  intro ε he
  obtain ⟨n,hn⟩ := ((rate_tendsto H).eventually (gt_mem_nhds (lt_min he h))).exists
  have small : rate H n < ε := hn.trans_le (min_le_left _ _)
  exact ⟨Nat.pair n n,fun i => by cases i <;> simpa using small⟩

end
end Tame.Ray.Box
end

/-! ## TripleArray -/
section

/-!
# Nested scales for the two levels and the model parameters

Along the last index the shape and rear level are fixed while the front
level tends to zero. The middle index then lets μ tend to zero at fixed p.
The outer index lets p and the rear level tend to zero.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

def cell (m n k : ℕ) := Nat.pair m (Nat.pair n k)

def tripleLevels (H : ℝ) := arrayLevels H

@[simp] theorem tripleLevels_first (H : ℝ) (m n k : ℕ) :
    tripleLevels H (cell m n k) false = rate H (Nat.pair n k) :=
  arrayLevels_first _ _ _

@[simp] theorem tripleLevels_second (H : ℝ) (m n k : ℕ) :
    tripleLevels H (cell m n k) true = rate H m :=
  arrayLevels_second _ _ _

theorem pair_rate_tendsto (H : ℝ) (n : ℕ) :
    Tendsto (fun k => rate H (Nat.pair n k)) atTop (𝓝 0) :=
  (rate_tendsto H).comp (tendsto_atTop_mono (Nat.right_le_pair n) tendsto_id)

end
end Tame.Ray.Box
end

/-! ## ShapeBoundary -/
section

/-! Compactness along any sequence in a fixed rear level, including their rear lines.
The width of the box may vary. We transport physical frames to the common
annulus before taking a limit. -/
namespace Tame.Ray.Box
open Set Topology Filter Split Metric
noncomputable section
variable {K : Knot} {R : ℕ → ConeTest K} {T : ℕ → PairLevel}

def castFrame {τ τ' : ℝ} (e : τ = τ') (x : FrameBase τ) : FrameBase τ' := e ▸ x

private theorem castFrame_eq {τ τ' : ℝ} (e : τ = τ') (x : FrameBase τ) (l : LineParam) :
    (castFrame e x).2 = x.2 ∧ vertices K 0 (castFrame e x) = vertices K 0 x ∧
      Rear.freeKey K (castFrame e x,l) = Rear.freeKey K (x,l) := by
  subst τ'
  exact ⟨rfl,rfl,rfl⟩

def atZero (s : Series T R) (j : ℕ) (z : (R j).S) : FrameBase (R 0).τ :=
  castFrame (s.common j).1 (Rear.physicalFrame (R j).hw (R j).hs z.val.1)

theorem atZero_gap (s : Series T R) (j : ℕ) (z : (R j).S) (i : Bool) :
    ((atZero s j z).2 i).val = gap (R j).w z.val.1 i := by
  unfold atZero
  rw [(castFrame_eq (K := K) (s.common j).1 _ (wz K (R j).hw (R j).hs z.val.1)).1]
  rfl

theorem atZero_vertices (s : Series T R) (j : ℕ) (z : (R j).S) :
    vertices K 0 (atZero s j z) = vertices K (R j).w z.val.1 := by
  unfold atZero
  rw [(castFrame_eq (K := K) (s.common j).1 _ (wz K (R j).hw (R j).hs z.val.1)).2.1]
  simp [vertices,gap,Rear.physicalFrame]

private theorem atZero_key (s : Series T R) (j : ℕ) (z : (R j).S) :
    Rear.key K (R j).hw (R j).hs z.val.1 =
      Rear.freeKey K (atZero s j z,wz K (R j).hw (R j).hs z.val.1) := by
  exact (castFrame_eq (K := K) (s.common j).1 _ _).2.2.symm

/-- Express the whole test, including both hits and stations, in physical gaps. -/
def physicalTest (s : Series T R) (j : ℕ) (z : (R j).S) : TestPoint (R 0).τ :=
  (atZero s j z,z.val.2)

def physicalTimes {τ : ℝ} (y : TestPoint τ) :=
  six y.1.1 y.2.1 y.2.2.1 (y.1.2 false) (y.1.2 true)

theorem physical_times (s : Series T R) (j : ℕ) (z : (R j).S) :
    physicalTimes (physicalTest s j z) = timesOf (R j).hw (R j).hs z.val := by
  have cast {τ τ' : ℝ} (e : τ = τ') (x : FrameBase τ) (y : Time × Time × ℝ × ℝ) :
      physicalTimes (castFrame e x,y) = physicalTimes (x,y) := by subst τ'; rfl
  exact cast (s.common j).1 (Rear.physicalFrame (R j).hw (R j).hs z.val.1) z.val.2

private theorem row_incidence_closed (K : Knot) (τ : ℝ) (i : Fin 4) :
    IsClosed {y : FrameBase τ × LineParam | vertices K 0 y.1 i ∈ through K y.2} := by
  have ca : Continuous (fun y : FrameBase τ × LineParam => K.curve y.2.1.val) :=
    K.continuous.comp continuous_snd.fst.subtype_val
  have cv : Continuous (fun y : FrameBase τ × LineParam => y.2.2.val) :=
    continuous_snd.snd.subtype_val
  have nz (y : FrameBase τ × LineParam) : y.2.2.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  simp_rw [through,(axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)]
  exact isClosed_eq (lineCode_eval_continuous ca cv nz
    ((continuous_apply i).comp ((vertices_continuous K 0).comp continuous_fst))) continuous_const

variable {budget : ℕ → ℝ} {L : Set (Set Space)} {H : ℝ}

private theorem row_rear (h : Controlled (tripleLevels H) R budget L)
    (pos : 0 < H) (small : H < 3/4) (m : ℕ) (n : ℕ → ℕ)
    (z : ∀ k, (R (Nat.pair m (n k))).S) :
    ∃ r : ℝ, 0 < r ∧ ∀ k, ((atZero h.toSeries (Nat.pair m (n k)) (z k)).2 true).val ∈ Icc r (1-r) := by
  obtain ⟨r,hr,_,face⟩ := gap_faces K (rate_pos pos m) small
  refine ⟨r,hr,?_⟩
  intro k
  let j := Nat.pair m (n k)
  let D := R j
  let y := (z k).val.1
  have eq : growth K D.hw D.hs y true * D.C true y = rate H m :=
    ((z k).property.1 true).trans ((congrFun (h.levels j) true).trans (arrayLevels_second _ _ _))
  have le : rate H m ≤ H := div_le_self pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have b := face (wz K D.hw D.hs y) _ (start_mem D.ht y true)
    (gap D.w y true) ((Rear.physicalFrame D.hw D.hs y).2 true).property _ ((h.marked j).bc true y)
  rw [atZero_gap]
  refine ⟨(lt_of_not_ge (fun a => (b.1 a).ne eq)).le,?_⟩
  exact (lt_of_not_ge (fun a => (b.2 a).not_ge (eq.le.trans le))).le

/-- A row, a subsequence and a diagonal all keep the same rear level.
Only the front index needs to tend to infinity. -/
theorem Controlled.array_limit (h : Controlled (tripleLevels H) R budget L)
    (pos : 0 < H) (small : H < 3/4) (m : ℕ) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (z : ∀ k, (R (Nat.pair m (n k))).S) :
    ∃ (φ : ℕ → ℕ) (y : TestPoint (R 0).τ) (l : LineParam),
      StrictMono φ ∧
      Tendsto (fun j => physicalTest h.toSeries (Nat.pair m (n (φ j))) (z (φ j))) atTop (𝓝 y) ∧
      (y.1.2 false).val = 0 ∧ (y.1.2 true).val ∈ Ioo (0:ℝ) 1 ∧
      vertices K 0 y.1 2 ∈ through K l ∧ vertices K 0 y.1 3 ∈ through K l ∧
      ((∀ i, vertices K 0 y.1 i ∈ through K l) → Rear.BoundaryStraddling K L y.1 l) := by
  let a (k) := Nat.pair m (n k)
  let u (k) := (z k).val.1
  let v (k) := atZero h.toSeries (a k) (z k)
  let w (k) := wz K (R (a k)).hw (R (a k)).hs (u k)
  let seq (k) := (v k,w k)
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let record (j) := (physicalTest h.toSeries (a j) (z j), w j)
  have window (j) : record j ∈ testWindow K (R 0).τ ×ˢ (univ : Set LineParam) :=
    ⟨⟨trivial,trivial,trivial,(z j).property.2.2.2.1,(z j).property.2.2.2.2.1⟩,trivial⟩
  obtain ⟨⟨y,l⟩,_,φ,mono,all⟩ :=
    ((compact_testWindow K _).prod isCompact_univ).tendsto_subseq window
  let x := y.1
  have con : Tendsto (seq ∘ φ) atTop (𝓝 (x,l)) :=
    all.fst_nhds.fst_nhds.prodMk_nhds all.snd_nhds
  have cv (i : Bool) : Continuous (fun y : FrameBase (R 0).τ => (y.2 i).val) :=
    ((continuous_apply i).comp continuous_snd).subtype_val
  obtain ⟨r,hr,keep⟩ := row_rear h pos small m n z
  have b : (x.2 true).val ∈ Icc r (1-r) :=
    isClosed_Icc.mem_of_tendsto (((cv true).tendsto x).comp con.fst_nhds)
      (Eventually.of_forall (fun j => keep (φ j)))
  have rear : (x.2 true).val ∈ Ioo (0:ℝ) 1 := ⟨hr.trans_le b.1,by linarith [b.2]⟩
  have w2 : vertices K 0 x 2 ∈ through K l := by
    apply (row_incidence_closed K (R 0).τ 2).mem_of_tendsto con
    apply Eventually.of_forall
    intro j
    change vertices K 0 (v (φ j)) 2 ∈ through K (w (φ j))
    unfold v w
    rw [atZero_vertices,wz_line]
    change K.curve (start (u (φ j)) true) - K.curve (start (u (φ j)) true) ∈
      Submodule.span ℝ {chord K (R (a (φ j))).w (u (φ j))}
    rw [sub_self]
    exact Submodule.zero_mem _
  have w3 : vertices K 0 x 3 ∈ through K l := by
    apply (row_incidence_closed K (R 0).τ 3).mem_of_tendsto con
    apply Eventually.of_forall
    intro j
    change vertices K 0 (v (φ j)) 3 ∈ through K (w (φ j))
    unfold v w
    rw [atZero_vertices,wz_line]
    change chord K (R (a (φ j))).w (u (φ j)) ∈
      Submodule.span ℝ {chord K (R (a (φ j))).w (u (φ j))}
    exact Submodule.subset_span (mem_singleton _)
  have lim := ((Rear.freeKey_cont K).tendsto (x,l)).comp con
  have safe (on : ∀ i, vertices K 0 x i ∈ through K l) : Rear.BoundaryStraddling K L x l := by
    apply h.boundary (a 0) x l on
    apply mem_closure_of_tendsto lim
    apply Eventually.of_forall
    intro j
    refine ⟨a (φ j),u (φ j),?_,atZero_key h.toSeries _ (z (φ j))⟩
    exact ((z (φ j)).property.1 true).trans ((congrFun (h.levels _) true).trans (by simp [a,tripleLevels]))
  refine ⟨φ,y,l,mono,all.fst_nhds,?_,rear,w2,w3,safe⟩
  -- The very same limit records the unweighted front increase.
  have zero : increase K l (start x false) (x.2 false).val = 0 := by
    refine tendsto_nhds_unique lim.snd_nhds.snd_nhds.fst_nhds.snd_nhds ?_
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [(((rate_tendsto H).comp hn).comp mono.tendsto_atTop).eventually
      (gt_mem_nhds (half_pos he))] with j small
    let i := φ j
    change dist (Rear.freeKey K (seq i)).2.2.1.2 0 < ε
    rw [Real.dist_eq,sub_zero]
    have eq := atZero_key h.toSeries _ (z i)
    change Rear.key K (R (a i)).hw (R (a i)).hs (u i) = Rear.freeKey K (seq i) at eq
    rw [← eq]
    exact small_increase (((z i).property.1 false).trans
      ((congrFun (h.levels _) false).trans (arrayLevels_first _ _ _)))
      ((h.marked _).bc _ _) (rate_pos pos _) (le_of_lt small)
  apply le_antisymm _ (x.2 false).property.1
  by_contra! hpos
  have arc := arc_of_zero hpos zero
  have lt := lt_add_of_pos_right (start x false) hpos
  have all : ∀ i, vertices K 0 x i ∈ through K l := by
    intro i
    fin_cases i
    · exact arc _ (left_mem_Icc.mpr lt.le)
    · simpa [vertices,gap,start] using arc _ (right_mem_Icc.mpr lt.le)
    · exact w2
    exact w3
  exact (safe all).good (rational_of_arc K _ lt arc)

end
end Tame.Ray.Box
end

/-! ## EndTimes -/
section

/-! An active contact in a section interval must lift to an endpoint.
The integer part of the clock then distinguishes its lifts on a bounded window. -/
namespace Tame.Ray.Box
open Set
variable {K : Knot} {P I : Set Space}

theorem section_active_finite (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) :
    (I ∩ K.activeImage P).Finite := by
  obtain ⟨t,_,lift,_,_⟩ := hi
  let C := connectedComponentIn (K.curve ⁻¹' P) t
  have left : {u | IsLeast C u}.Subsingleton := fun _ ha _ hb => IsLeast.unique ha hb
  have right : {u | IsGreatest C u}.Subsingleton := fun _ ha _ hb => IsGreatest.unique ha hb
  apply ((left.finite.union right.finite).image K.curve).subset
  rintro x ⟨hx,active⟩
  rw [lift] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed hp)] at active
  refine ⟨u,?_,rfl⟩
  by_cases l : ∀ a ∈ C, u ≤ a
  · exact Or.inl ⟨hu,fun _ ha => l _ ha⟩
  by_cases r : ∀ b ∈ C, b ≤ u
  · exact Or.inr ⟨hu,fun _ hb => r _ hb⟩
  push_neg at l r
  obtain ⟨a,ha,au⟩ := l
  obtain ⟨b,hb,ub⟩ := r
  have sub : Ioo a b ⊆ K.curve ⁻¹' P :=
    Ioo_subset_Icc_self.trans ((isPreconnected_connectedComponentIn.ordConnected.out ha hb).trans
      (connectedComponentIn_subset _ _))
  exact (active.2 (interior_maximal sub isOpen_Ioo ⟨au,ub⟩)).elim

theorem section_times_finite (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) :
    {t : ℝ | t ∈ Icc (0:ℝ) 3 ∧ K.curve t ∈ I ∩ K.activeImage P}.Finite := by
  apply ((section_active_finite hp hi).prod (finite_Icc ⌊(0:ℝ)⌋ ⌊(3:ℝ)⌋)).of_injOn
    (f := fun t => (K.curve t,⌊t⌋))
  · exact fun _ h => ⟨h.2,Int.floor_mono h.1.1,Int.floor_mono h.1.2⟩
  intro x _ y _ eq
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  have fract := fract_of_curve_eq e
  unfold Int.fract at fract
  rw [f] at fract
  exact sub_left_inj.mp fract

end Tame.Ray.Box
end

/-! ## EndGaps -/
section

/-!
# Positive lower bounds from active endpoints

The two lifted times lie between zero and three. Only finitely many
ordered pairs occur there in a fixed active section. For W and Z those
two times also determine the line used for the growth measurement.
-/

namespace Tame.Ray.Box
open Set
variable {K : Knot} {P I : Set Space}

private theorem endpoint_lower (hp : P ∈ Support.planes K) (hi : SectionInterval K P I)
    (f : ℝ × ℝ → ℝ) (i : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {τ w : ℝ} (_ht : 0 < τ) (_hw : 0 < w) (_hs : w < 1/2)
      (x : FrameBase τ), K.curve (start x i) ∈ I ∩ K.activeImage P →
      K.curve (start x i + gap w x i) ∈ I ∩ K.activeImage P →
      0 < f (start x i,start x i + gap w x i) → ε ≤ f (start x i,start x i + gap w x i) := by
  let A := {t : ℝ | t ∈ Icc (0:ℝ) 3 ∧ K.curve t ∈ I ∩ K.activeImage P}
  have ha : A.Finite := section_times_finite hp hi
  let B := (A ×ˢ A) ∩ {q | 0 < f q}
  have hb : B.Finite := (ha.prod ha).subset inter_subset_left
  have lower : ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ B, ε ≤ f q := by
    by_cases ne : B.Nonempty
    · obtain ⟨q,hq,least⟩ := B.exists_min_image f hb ne
      exact ⟨f q,hq.2,least⟩
    exact ⟨1,one_pos,fun q hq => (ne ⟨q,hq⟩).elim⟩
  obtain ⟨ε,he,low⟩ := lower
  refine ⟨ε,he,?_⟩
  intro τ w ht hw hs x a b pos
  obtain ⟨a₀,a₂⟩ := start_mem ht x i
  obtain ⟨g₀,g₁⟩ := gap_mem hs x i
  exact low _ ⟨⟨⟨⟨a₀,by linarith⟩,a⟩,⟨⟨by linarith,by linarith⟩,b⟩⟩,pos⟩

theorem endpoint_gap_lower (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {τ w : ℝ} (_ht : 0 < τ) (_hw : 0 < w) (_hs : w < 1/2)
      (x : FrameBase τ), vertices K w x 0 ∈ I ∩ K.activeImage P →
      vertices K w x 1 ∈ I ∩ K.activeImage P → ε ≤ gap w x false := by
  obtain ⟨ε,he,low⟩ := endpoint_lower hp hi (fun q => q.2 - q.1) false
  refine ⟨ε,he,?_⟩
  intro τ w ht hw hs x a b
  have h := low ht hw hs x a b
  simpa only [add_sub_cancel_left] using
    h (sub_pos.mpr (lt_add_of_pos_right _ (hw.trans_le (gap_mem hs x false).1)))

theorem endpoint_growth_lower (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {τ w : ℝ} (_ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
      (x : FrameBase τ), vertices K w x 2 ∈ I ∩ K.activeImage P →
      vertices K w x 3 ∈ I ∩ K.activeImage P →
      0 < growth K hw hs x true → ε ≤ growth K hw hs x true := by
  let f (q : ℝ × ℝ) :=
    let l := axisLine (K.curve q.1) (K.curve q.2 - K.curve q.1)
    lineCoordinate K.curve l q.2 - lineCoordinate K.curve l q.1
  obtain ⟨ε,he,low⟩ := endpoint_lower hp hi f true
  refine ⟨ε,he,?_⟩
  intro τ w ht hw hs x a b
  unfold growth increase
  rw [wz_line]
  exact low ht hw hs x a b

end Tame.Ray.Box
end

/-! ## PairSigns -/
section

/-!
# Signs forced by opposite displacements

The determinant of the two unsigned columns is positive in model order.
Cramer's rule expresses each sign test as a positive column sum times
the square of the displacement, divided by this determinant.
-/
namespace Tame.Ray.Box.ConeTest
open Displacement

theorem pair_signs {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {i j : Fin 6} (lt : i < j) {a x y : ℝ} (ha : a ≠ 0)
    (eq : pairMix (Model.orient i • f i) (Model.orient j • f j) x y = (a,-a)) :
    0 < (a * Model.orient i) * x ∧ 0 < (-a * Model.orient j) * y := by
  have pos : 0 < det (f i) (f j) := sub_pos.mpr (sec.det i j lt)
  have e : pairMix (f i) (f j) (Model.orient i * x) (Model.orient j * y) = (a,-a) := by
    rw [← eq]
    apply Prod.ext <;> simp [pairMix] <;> ring
  obtain ⟨hx,hy⟩ := cramer_unique pos.ne' e
  have left : a * det (a,-a) (f j) = a^2 * ((f j).1 + (f j).2) := by
    simp only [det]
    ring
  have right : -a * det (f i) (a,-a) = a^2 * ((f i).1 + (f i).2) := by
    simp only [det]
    ring
  constructor
  · rw [mul_assoc, ← hx, ← mul_div_assoc, left]
    exact div_pos (mul_pos (sq_pos_of_ne_zero ha) (sec.first j).2.2) pos
  · rw [mul_assoc, ← hy, ← mul_div_assoc, right]
    exact div_pos (mul_pos (sq_pos_of_ne_zero ha) (sec.first i).2.2) pos

end Tame.Ray.Box.ConeTest
end

/-! ## ForcedSigns -/
section

/-!
# Opposite displacements force two active contacts

Testing the two stations with the constant pair (a, -a) excludes every
single column. In increasing angular order the signs of the two coefficients
are determined, including the reorientation of the physical columns.
-/
namespace Tame.Ray.Box.ConeTest
open Set Split Displacement
noncomputable section
variable {K : Knot} (D : ConeTest K)

/-- Arbitrarily close to the contact the oriented height is positive. -/
def side (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (z : TestPoint D.τ) (i : Fin 6) (s : ℝ) : Prop :=
  upAt (fun t => s * (H (K.curve t) - d)) (D.time z i)

def Opposite (b : D.B) {P : Set Space} (A : PlaneEquation P) : Prop :=
  ∀ a : ℝ, a ≠ 0 → ∃ z : D.S, D.base z ∈ connectedComponent b ∧
    ∃ i j : Fin 6, i < j ∧
      D.side A.H A.d z.val i (a * Model.orient i) ∧
      D.side A.H A.d z.val j (-a * Model.orient j) ∧
      K.curve (D.time z.val i) ∈ K.activeImage P ∧
      K.curve (D.time z.val j) ∈ K.activeImage P

private theorem ordered_cover {p q : Vertex → Prop} (h : TwoActive p q) :
    ∃ i j : Vertex, i < j ∧ Covers p q i j := by
  obtain ⟨i,j,ne,cover⟩ := h
  rcases ne.lt_or_gt with lt | gt
  · exact ⟨i,j,lt,cover⟩
  · exact ⟨j,i,gt,fun k hk => (cover k hk).symm⟩

private theorem allowed_side {P : Set Space} (A : PlaneEquation P) {z : TestPoint D.τ}
    {i : Fin 6} (on : K.curve (D.time z i) ∈ P) {s c : ℝ}
    (hc : Allowed (upAt (fun t => A.H (K.curve t) - A.d) (D.time z i))
      (downAt (fun t => A.H (K.curve t) - A.d) (D.time z i)) c)
    (pos : 0 < s * c) :
    D.side A.H A.d z i s ∧ K.curve (D.time z i) ∈ K.activeImage P := by
  have zero : P = {y | A.H y - A.d = 0} := by simp only [A.plane, sub_eq_zero]
  have hz : A.H (K.curve (D.time z i)) - A.d = 0 := by
    simpa only [zero, mem_setOf_eq] using on
  have active : K.curve (D.time z i) ∈ K.activeImage P := by
    rw [zero, K.curve_mem_activeImage_zero_iff (h := fun y => A.H y - A.d) hz]
    rcases mul_pos_iff.mp pos with ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl (hc.1 h)
    · exact Or.inr (hc.2 h)
  refine ⟨?_,active⟩
  unfold side upAt
  rcases mul_pos_iff.mp pos with ⟨hs,hc'⟩ | ⟨hs,hc'⟩
  · have up := hc.1 hc'
    exact closure_mono (fun _ h => mul_pos hs h) up
  · have down := hc.2 hc'
    exact closure_mono (fun _ h => mul_pos_of_neg_of_neg hs h) down

theorem opposite_of_universal (reg : D.Regular) {b : D.B} {P : Set Space}
    {A : PlaneEquation P} (h : D.Universal b P A) : D.Opposite b A := by
  intro a ha
  obtain ⟨z,hz,hit⟩ := h.2 (fun i _ => if i then -a else a) (fun _ => continuous_const)
  obtain ⟨on,sp⟩ := h.1 z hz
  obtain ⟨i,j,lt,cov⟩ := ordered_cover
    (cone_two_active A.plane on sp)
  change D.cone A.H A.d z.val (a,-a) at hit
  obtain ⟨c,hc,eq⟩ := hit
  rw [mix_eq_pair lt.ne cov _ hc] at eq
  obtain ⟨pi,pj⟩ := pair_signs (reg.real _ z.property).fit.sectors lt ha eq
  obtain ⟨si,ai⟩ := D.allowed_side A (z := z.val) (i := i) (on _) (hc i) pi
  obtain ⟨sj,aj⟩ := D.allowed_side A (z := z.val) (i := j) (on _) (hc j) pj
  exact ⟨z,hz,i,j,lt,si,sj,ai,aj⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## ConeEndpoints -/
section

/-! Activity at a pair of endpoints forces a positive lower bound
on the front gap or on the rear increase. This rules out both members
of either frame pair being active sufficiently far in the array. -/
namespace Tame.Ray.Box
open Set Topology Filter Split
noncomputable section
variable {K : Knot} {H : ℝ} {R : ℕ → ConeTest K} {P I J : Set Space}
    {b : ∀ n, (R n).B} {budget : ℕ → ℝ} {L : Set (Set Space)}

def Trimmed (D : ConeTest K) (P I J : Set Space) (b : D.B) : Prop :=
  ∀ z : D.S, D.base z ∈ connectedComponent b →
    WithinIntervals K D.w z.val.1 I J ∧
    ¬ ((D.base z).val 0 ∈ K.activeImage P ∧ (D.base z).val 1 ∈ K.activeImage P) ∧
    ¬ ((D.base z).val 2 ∈ K.activeImage P ∧ (D.base z).val 3 ∈ K.activeImage P)

theorem Controlled.short_front (h : Controlled (tripleLevels H) R budget L) (pos : 0 < H) (small : H < 3/4) (m n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : (R (cell m n k)).S, gap (R (cell m n k)).w z.val.1 false < ε := by
  by_contra! many
  obtain ⟨f,mono,bad⟩ := extraction_of_frequently_atTop many
  choose z big using bad
  obtain ⟨φ,_,_,_,cv,zero,_⟩ := h.array_limit pos small m (fun j => Nat.pair n (f j))
    (tendsto_atTop_mono (fun j => Nat.right_le_pair n (f j)) mono.tendsto_atTop) z
  have d := (continuous_subtype_val.tendsto _).comp (cv.fst_nhds.snd_nhds.apply_nhds false)
  obtain ⟨j,u⟩ := (d.eventually (gt_mem_nhds (zero.trans_lt he))).exists
  exact (big (φ j)).not_gt ((atZero_gap h.toSeries _ _ false).symm.trans_lt u)

theorem PinnedCone.trim (pin : PinnedCone (tripleLevels H) R P I J b)
    (h : Controlled (tripleLevels H) R budget L) (hH : 0 < H) (smallH : H < 3/4) :
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop,
      Trimmed (R (cell m n k)) P I J (b (cell m n k)) := by
  obtain ⟨u,hu,front⟩ := endpoint_gap_lower pin.listed pin.left
  obtain ⟨v,hv,rear⟩ := endpoint_growth_lower pin.listed pin.right
  obtain ⟨a,ha,arc⟩ := h.toSeries.arcs pin.listed pin.left pin.right
  filter_upwards [(rate_tendsto H).eventually (gt_mem_nhds ha),
    (rate_tendsto H).eventually (gt_mem_nhds (half_pos hv))] with m hm small
  intro n
  filter_upwards [h.short_front hH smallH m n hu,
    (pair_rate_tendsto H n).eventually (gt_mem_nhds ha)] with k short hk
  let j := cell m n k
  have levels : ∀ i, tripleLevels H j i < a := by
    intro i
    cases i
    · simpa only [j,tripleLevels_first] using hk
    simpa only [j,tripleLevels_second] using hm
  intro z hz
  obtain ⟨f0,f1,f2,f3⟩ := pin.ends j _ hz
  refine ⟨arc j levels z (pin.ends j _ hz),?_,?_⟩
  · rintro ⟨x,y⟩
    exact (short z).not_ge (front (R j).ht (R j).hw (R j).hs z.val.1 ⟨f0,x⟩ ⟨f1,y⟩)
  rintro ⟨x,y⟩
  have eq := z.property.1 true
  rw [h.levels j,tripleLevels_second] at eq
  have mul := ((h.marked j).bc true z.val.1).1
  have pos : 0 < growth K (R j).hw (R j).hs z.val.1 true := by
    apply pos_of_mul_pos_left _ (show 0 ≤ (R j).C true z.val.1 by linarith)
    exact eq.symm ▸ rate_pos hH m
  have ge := rear (R j).ht (R j).hw (R j).hs z.val.1 ⟨f2,x⟩ ⟨f3,y⟩ pos
  change rate H m < v/2 at small
  exact (h.toSeries.growth_small hv j z true (by rwa [tripleLevels_second])).not_ge ge

theorem PinnedCone.signs {T : ℕ → PairLevel} (pin : PinnedCone T R P I J b)
    (s : Series T R) (j : ℕ) (A : PlaneEquation P) : (R j).Opposite (b j) A :=
  (R j).opposite_of_universal (s.marked j).reg (pin.universal j A)

end
end Tame.Ray.Box
end

/-! ## ScaleArray -/
section

/-!
# The three nested limits with all admitted signs

The common choices precede the displacement tests. Opposite scalar
requests produce two active contacts on the same record. Different
requests may and generally will select different records.
-/
namespace Tame.Ray.Box
open Set Topology Filter Split
noncomputable section
variable {K : Knot}

structure ScaleArray (K : Knot) (L : Set (Set Space)) where
  H : ℝ
  pos : 0 < H
  small : H < 3/4
  R : ℕ → ConeTest K
  P : Set Space
  I : Set Space
  J : Set Space
  b : ∀ i, (R i).B
  control : Controlled (tripleLevels H) R (fun i => tripleLevels H i false) L
  pin : PinnedCone (tripleLevels H) R P I J b
  p : ℕ → ℝ
  μ : ℕ → ℕ → ℝ
  κ : ℕ → ℕ → ℝ
  params : ∀ m n k,
    let D := R (cell m n k)
    D.p = p m ∧ D.μ = μ m n ∧ D.κ.val = κ m n
  sizes : ∀ m n, 0 < p m ∧ p m < 1/2 ∧ 0 < μ m n ∧ 2*μ m n < p m ∧
    0 < κ m n ∧ κ m n ≤ (μ m n)^2 ∧ μ m n ≤ (p m)^2
  p_zero : Tendsto p atTop (𝓝 0)
  μ_zero : ∀ m, Tendsto (μ m) atTop (𝓝 0)
  gap_zero : ∀ m n, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ z : (R (cell m n k)).S, gap (R (cell m n k)).w z.val.1 false < ε
  separate : ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop,
    Trimmed (R (cell m n k)) P I J (b (cell m n k))
  both : ∀ i, ∀ A : PlaneEquation P, (R i).Opposite (b i) A

namespace ScaleArray
variable {L : Set (Set Space)} (A : ScaleArray K L)

theorem errors_zero (m n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i x, ∀ r ∈ Icc 0 (lastStation K),
      ‖(A.R (cell m n k)).E i x r‖ < ε := by
  filter_upwards [(pair_rate_tendsto A.H n).eventually (gt_mem_nhds he)] with k hk
  intro i x r hr
  apply (A.control.errors _ i x r hr).trans
  simpa only [tripleLevels_first] using hk

end ScaleArray
end
end Tame.Ray.Box
end

/-! ## RowData -/
section

/-! Recorded parameters for a fixed outer and middle index. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

abbrev test (m n k : ℕ) := A.R (cell m n k)

def clock6 {m n k : ℕ} (z : (A.test m n k).S) :=
  timesOf (A.test m n k).hw (A.test m n k).hs z.val

def factor (t : Fin 6 → ℝ) (r : ℝ) :=
  1 + r / max (A.R 0).c ‖K.curve (t 3) - K.curve (t 0)‖

def mark {m n k : ℕ} (z : (A.test m n k).S) (i : Bool) :=
  (A.test m n k).value i z.val

def Signed {m n k : ℕ} (E : PlaneEquation A.P) (a other : ℝ) (i j : Fin 6)
    (z : (A.test m n k).S) : Prop :=
  (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) ∧
    i < j ∧ (A.test m n k).side E.H E.d z.val i (a * Model.orient i) ∧
    (A.test m n k).side E.H E.d z.val j (other * Model.orient j)

structure Cluster (m n : ℕ) (E : PlaneEquation A.P) (a other : ℝ) where
  z : ∀ k, (A.test m n k).S
  φ : ℕ → ℕ
  mono : StrictMono φ
  i : Fin 6
  j : Fin 6
  signed : ∀ k, A.Signed E a other i j (z (φ k))
  y : TestPoint (A.R 0).τ
  limit : Tendsto (fun k => physicalTest A.control.toSeries (cell m n (φ k)) (z (φ k))) atTop (𝓝 y)
  l : LineParam
  front : (y.1.2 false).val = 0
  rear : (y.1.2 true).val ∈ Ioo (0:ℝ) 1
  W : vertices K 0 y.1 2 ∈ through K l
  Z : vertices K 0 y.1 3 ∈ through K l
  boundary : (∀ u, vertices K 0 y.1 u ∈ through K l) → Rear.BoundaryStraddling K L y.1 l

namespace Cluster
variable {A : ScaleArray K L} {m n : ℕ} {E : PlaneEquation A.P} {a b : ℝ}
    (c : A.Cluster m n E a b)

abbrev x := c.y.1
def t := physicalTimes c.y
def r (i : Bool) := if i then c.y.2.2.2.2 else c.y.2.2.2.1

theorem ct : Tendsto (fun k => A.clock6 (c.z (c.φ k))) atTop (𝓝 c.t) := by
  have h : Continuous (physicalTimes (τ := (A.R 0).τ)) := by
    apply continuous_pi
    intro i
    unfold physicalTimes
    apply six_time_cont continuous_fst.fst continuous_snd.fst continuous_snd.snd.fst _ _ i
    all_goals exact ((continuous_apply _).comp continuous_fst.snd).subtype_val
  exact ((h.tendsto c.y).comp c.limit).congr'
    (Eventually.of_forall fun i => physical_times A.control.toSeries (cell m n (c.φ i)) (c.z (c.φ i)))

theorem cr (u : Bool) : Tendsto (fun k => A.mark (c.z (c.φ k)) u) atTop (𝓝 (c.r u)) := by
  cases u
  · exact c.limit.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  exact c.limit.snd_nhds.snd_nhds.snd_nhds.snd_nhds

end Cluster

end
end Tame.Ray.Box.ScaleArray
end

/-! ## RowBounds -/
section

/-! The same positive margin separates both limiting station factors
from one and from one another, independently of the row and column. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split Metric
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

def margin := min (A.R 0).ρ (A.R 0).σ / max (A.R 0).c (diam (range K.curve))
def upper := 1 + lastStation K / (A.R 0).c

theorem margin_pos : 0 < A.margin :=
  div_pos (lt_min A.control.pos.2.2.1 A.control.pos.2.1)
    ((A.R 0).hc.trans_le (le_max_left _ _))

private theorem denominator (t : Fin 6 → ℝ) :
    max (A.R 0).c ‖K.curve (t 3) - K.curve (t 0)‖ ∈
      Icc (A.R 0).c (max (A.R 0).c (diam (range K.curve))) := by
  refine ⟨le_max_left _ _,max_le_max le_rfl ?_⟩
  rw [← dist_eq_norm]
  exact dist_le_diam_of_mem (knot_compact K).isBounded ⟨_,rfl⟩ ⟨_,rfl⟩

theorem raw_bounds {m n k : ℕ} (z : (A.test m n k).S) :
    (∀ i, A.mark z i ∈ Icc (A.R 0).ρ (lastStation K)) ∧
    (A.R 0).σ ≤ |A.mark z false - A.mark z true| := by
  obtain ⟨_,_,sep,hr,hs,_,_,pr,ps⟩ := z.property
  obtain ⟨_,sig,rho,_⟩ := A.control.common (cell m n k)
  refine ⟨?_,sig.ge.trans sep⟩
  have iso := secant_isometry K (A.test m n k).ht z.val.1.1
  have mem := secant_mem K z.val.1.1
  intro i
  cases i
  · exact ⟨rho.ge.trans (counted_ge iso mem hr.1 pr),hr.2⟩
  · exact ⟨rho.ge.trans (counted_ge iso mem hs.1 ps),hs.2⟩

theorem factor_strictMono (A : ScaleArray K L) (t : Fin 6 → ℝ) : StrictMono (A.factor t) := by
  intro r s rs
  exact add_lt_add_right (div_lt_div_of_pos_right rs ((A.R 0).hc.trans_le (le_max_left _ _))) _

theorem sweep_gap (A : ScaleArray K L) {m n k : ℕ} (z : (A.test m n k).S) (i : Bool) :
    (A.R 0).σ ≤ |A.mark z i - A.mark z (!i)| := by
  have sep := (A.raw_bounds z).2
  cases i
  · exact sep
  rw [abs_sub_comm]
  exact sep

theorem factor_mem (t : Fin 6 → ℝ) {r : ℝ} (h : r ∈ Icc (A.R 0).ρ (lastStation K)) :
    A.factor t r ∈ Icc (1 + A.margin) A.upper := by
  have pos := A.control.pos.2.2.1.le.trans h.1
  have den := A.denominator t
  exact ⟨add_le_add le_rfl (div_le_div₀ pos ((min_le_left _ _).trans h.1)
    ((A.R 0).hc.trans_le den.1) den.2),
    add_le_add le_rfl (div_le_div₀ (pos.trans h.2) h.2 (A.R 0).hc den.1)⟩

theorem factor_apart (t : Fin 6 → ℝ) {r s : ℝ} (sep : (A.R 0).σ ≤ |r - s|) :
    A.margin ≤ |A.factor t r - A.factor t s| := by
  have den := A.denominator t
  have pos := (A.R 0).hc.trans_le den.1
  unfold factor
  rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos pos]
  exact div_le_div₀ (abs_nonneg _) ((min_le_right _ _).trans sep) pos den.2

namespace Cluster
variable {A : ScaleArray K L} {m n : ℕ} {E : PlaneEquation A.P} {a other : ℝ}
  (c : A.Cluster m n E a other)

theorem bound (i : Bool) : A.factor c.t (c.r i) ∈ Icc (1 + A.margin) A.upper := by
  have h : c.r i ∈ Icc (A.R 0).ρ (lastStation K) :=
    isClosed_Icc.mem_of_tendsto (c.cr i)
      (Eventually.of_forall fun k => (A.raw_bounds (c.z (c.φ k))).1 i)
  exact A.factor_mem c.t h

theorem apart : A.margin ≤ |A.factor c.t (c.r false) - A.factor c.t (c.r true)| := by
  have sep : (A.R 0).σ ≤ |c.r false - c.r true| :=
    isClosed_Ici.mem_of_tendsto ((c.cr false).sub (c.cr true)).abs
      (Eventually.of_forall fun k => (A.raw_bounds (c.z (c.φ k))).2)
  exact A.factor_apart c.t sep

end Cluster
end
end Tame.Ray.Box.ScaleArray
end

/-! ## SweepTripleAlgebra -/
section

/-! Two rays on the common frame. The outer pair has negative transverse
offset and the middle hit has positive transverse offset. -/
namespace Tame.Ray.Box.ScaleArray.Sweep
noncomputable section

def outer (A U T : Space) (μ s : ℝ) := A + s • U - Model.ξ μ s • T

def innerHit (A U T : Space) (μ s : ℝ) := A + s • U + Model.ξ μ s • T

def slope (l x : Space →ₗ[ℝ] ℝ) (P G : Space) := x (G-P) / l (G-P)

/-- After projecting along PG the model on the outer ray is affine in s. -/
theorem outer_affine (L : Space →ₗ[ℝ] ℝ) (A U T P : Space) (μ s : ℝ) :
    L (outer A U T μ s - P) =
      (L (A-P) - μ * L T / 4) + s * (L U - 3 * (μ * L T) / 4) := by
  simp only [outer,Model.ξ,map_sub,map_add,map_smul,smul_eq_mul]
  ring

theorem middle_offset (L : Space →ₗ[ℝ] ℝ) (A U T : Space) (μ s : ℝ) :
    L (innerHit A U T μ s - outer A U T μ s) = (3*s+1)/2 * (μ * L T) := by
  simp only [innerHit,outer,Model.ξ,map_sub,map_add,map_smul,smul_eq_mul]
  ring

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepTripleSample -/
section

/-!
# Uniform approximation of each perturbed ray

At fixed positive μ the spatial error can be made as small as desired by
closing the front pair and shrinking the model-coordinate errors. The
estimate is uniform over the six clocks and the full raw station interval.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split Lift
noncomputable section

abbrev Clock := Fin 6 → ℝ

def longitudinal (A W Z : Space) (p : ℝ) := (1-p) • W + p • Z - A
def transverse (W Z : Space) (b : Bool) := if b then Z-W else -(Z-W)

def stationFactor (c : ℝ) (A W : Space) (r : ℝ) := 1 + r / max c ‖W-A‖

def ideal (A W Z : Space) (b : Bool) (p μ s : ℝ) :=
  outer A (longitudinal A W Z p) (transverse W Z b) μ s

theorem ideal_other (A W Z : Space) (b : Bool) (p μ s : ℝ) :
    ideal A W Z (!b) p μ s =
      innerHit A (longitudinal A W Z p) (transverse W Z b) μ s := by
  cases b <;> simp [ideal,outer,innerHit,transverse,sub_eq_add_neg]

variable (K : Knot) (c p μ κ : ℝ) (b : Bool)

def moved (u : ℝ × Model.Point) (x : Clock × ℝ) :=
  Split.sample c (K.curve (x.1 0)) (K.curve (x.1 0 + u.1)) (K.curve (x.1 3)) (K.curve (x.1 4))
    (if b then κ else 1-κ) (if b then -1 else 1) x.2 p μ u.2

theorem collapsed (t : Clock) (r : ℝ) :
    moved K c p μ κ b 0 (t,r) =
      ideal (K.curve (t 0)) (K.curve (t 3)) (K.curve (t 4)) b p μ
        (stationFactor c (K.curve (t 0)) (K.curve (t 3)) r) := by
  have same (A W : Space) (k : ℝ) : vector A A W k = W-A := by
    unfold vector
    rw [← add_smul,sub_add_cancel,one_smul]
  have mid (A : Space) : (1/2 : ℝ) • (A+A) = A := by
    rw [← two_smul ℝ,one_div,inv_smul_smul₀ two_ne_zero]
  unfold moved ideal outer Split.sample longitudinal stationFactor
  simp only [Prod.fst_zero,Prod.snd_zero,add_zero,frameMap_apply,mid,model,station,same,
    sub_self,smul_zero]
  cases b <;> simp only [transverse,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,
    neg_smul,smul_neg,sub_eq_add_neg,neg_neg,add_assoc]

theorem moved_cont (hc : 0 < c) :
    Continuous (fun z : (ℝ × Model.Point) × Clock × ℝ => moved K c p μ κ b z.1 z.2) := by
  have T (j : Fin 6) : Continuous (fun z : (ℝ × Model.Point) × Clock × ℝ => z.2.1 j) :=
    (continuous_apply j).comp continuous_snd.fst
  exact sample_cont hc (K.continuous.comp (T 0))
    (K.continuous.comp ((T 0).add continuous_fst.fst))
    (K.continuous.comp (T 3)) (K.continuous.comp (T 4)) continuous_const continuous_const
    continuous_snd.snd continuous_const continuous_const continuous_fst.snd

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## PentagonLimit -/
section

/-!
# The six times at a row limit

The first frame gap closes and the rear gap stays positive. The uniform
gaps in the ray problem preserve the strict inequalities involving the
two hits and the anchors. The bound used to turn off the cutoffs also
separates the last hit from the rear tip.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem time_limit (i : Fin 6) :
    Tendsto (fun k => A.clock6 (c.z (c.φ k)) i) atTop (𝓝 (c.t i)) :=
  tendsto_pi_nhds.mp c.ct i

theorem collapse : c.t 1 = c.t 0 := by
  change c.x.1.1.val + (c.x.2 false).val = c.x.1.1.val
  rw [show (c.x.2 false).val = 0 from c.front,add_zero]

theorem rear_gap : c.t 4 - c.t 3 = (c.x.2 true).val :=
  add_sub_cancel_left _ _

theorem on_plane (j : Fin 6) : K.curve (c.t j) ∈ A.P := by
  apply (listed_closed A.pin.listed).mem_of_tendsto
    ((K.continuous.tendsto _).comp (c.time_limit j))
  exact Eventually.of_forall fun k =>
    ((A.pin.universal (cell m n (c.φ k)) E).1 (c.z (c.φ k)) (c.signed k).1).1 j

private theorem gaps {D : ConeTest K} (reg : D.Regular) (z : D.S) :
    let t := timesOf D.hw D.hs z.val
    D.σ ≤ t 2 - t 0 ∧ D.σ ≤ t 3 - t 2 ∧ D.σ ≤ t 0 + 1 - t 5 := by
  have r := reg.real _ z.property
  obtain ⟨h₁,h₂,_,h₄⟩ := r.gaps
  dsimp [timesOf,orderedTimes,six]
  rw [add_sub_cancel_left,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  exact ⟨h₁,h₂,h₄⟩

theorem order :
    c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧
      c.t 4 < c.t 5 ∧ c.t 5 < c.t 0 + 1 := by
  have g (k : ℕ) :
      let t := A.clock6 (c.z (c.φ k))
      (A.R 0).σ ≤ t 2 - t 0 ∧ (A.R 0).σ ≤ t 3 - t 2 ∧
        (A.R 0).σ ≤ t 0 + 1 - t 5 := by
    rw [← (A.control.common (cell m n (c.φ k))).2.1]
    exact gaps (A.control.marked _).reg (c.z (c.φ k))
  have hs := A.control.pos.2.1
  refine ⟨sub_pos.mp (hs.trans_le ?_),sub_pos.mp (hs.trans_le ?_),
    sub_pos.mp (c.rear_gap.symm ▸ c.rear.1),?_,sub_pos.mp (hs.trans_le ?_)⟩
  · exact ge_of_tendsto' ((c.time_limit 2).sub (c.time_limit 0)) fun k => (g k).1
  · exact ge_of_tendsto' ((c.time_limit 3).sub (c.time_limit 2)) fun k => (g k).2.1
  · obtain ⟨ε,he,late⟩ := A.control.blue_margin
    exact sub_pos.mp (he.trans_le (ge_of_tendsto' ((c.time_limit 5).sub (c.time_limit 4))
      fun k => late _ (c.z (c.φ k))))
  · exact ge_of_tendsto' (((c.time_limit 0).add tendsto_const_nhds).sub (c.time_limit 5))
      fun k => (g k).2.2

end
end Tame.Ray.Box.ScaleArray.Cluster

/-!
# Position of the collapsed front point relative to the rear chord

The limiting rear line contains the two rear vertices. If it also
contains the front point, all four frame vertices lie on that line,
so the boundary condition applies.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem frame_points (j : Fin 4) : vertices K 0 c.x j = K.curve (c.t (frameIndex j)) := by
  have e (i) : (c.x.2 i).val = gap 0 c.x i := by simp [gap]
  exact (frame_at_gaps K c.x c.y.2.1 c.y.2.2.1 _ _ (e false) (e true) j).symm

theorem line_cases :
    (K.curve (c.t 0) ∈ through K c.l ∧ Rear.BoundaryStraddling K L c.x c.l) ∨
    (K.curve (c.t 4) ≠ K.curve (c.t 3) ∧
      K.curve (c.t 0) ∉ axisLine (K.curve (c.t 3)) (K.curve (c.t 4) - K.curve (c.t 3)) ∧
      K.curve (c.t 0) ∉ axisLine (K.curve (c.t 4)) (K.curve (c.t 3) - K.curve (c.t 4))) := by
  by_cases h : K.curve (c.t 0) ∈ through K c.l
  · refine Or.inl ⟨h,c.boundary ?_⟩
    intro j
    fin_cases j
    · rw [c.frame_points]
      exact h
    · rw [c.frame_points]
      change K.curve (c.t 1) ∈ through K c.l
      rw [c.collapse]
      exact h
    · exact c.W
    · exact c.Z
  obtain ⟨h02,h23,h34,h45,h50⟩ := c.order
  have ne := knot_distinct K h34 ((h45.trans h50).trans
    (add_lt_add_left (h02.trans h23) _))
  have w : K.curve (c.t 3) ∈ through K c.l := (c.frame_points 2) ▸ c.W
  have z : K.curve (c.t 4) ∈ through K c.l := (c.frame_points 3) ▸ c.Z
  refine Or.inr ⟨ne.symm,?_,?_⟩
  · rw [chord_line (A := K.curve c.l.1) (V := c.l.2) w z ne]
    exact h
  · rw [chord_line (A := K.curve c.l.1) (V := c.l.2) z w ne.symm]
    exact h

end
end Tame.Ray.Box.ScaleArray.Cluster

/-! The contact is the same continuous sample used for the diagonal
sweep. The gap and the model error tend to zero along a row. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}

theorem moved_hit (A : ScaleArray K L) {k : ℕ} (z : (A.test m n k).S) (b : Bool) :
    K.curve (A.clock6 z (if b then 5 else 2)) = moved K (A.R 0).c (A.p m) (A.μ m n) (A.κ m n) b
      (A.clock6 z 1 - A.clock6 z 0,(A.test m n k).E b z.val.1 (A.mark z b))
      (A.clock6 z,A.mark z b) := by
  have fit := ((A.control.marked (cell m n k)).reg.real _ z.property).fit
  obtain ⟨hp,hμ,hκ⟩ := A.params m n k
  rw [← (A.control.common (cell m n k)).2.2.2.1,← hp,← hμ,← hκ]
  cases b
  · simp only [moved,add_sub_cancel,Split.sample,Bool.false_eq_true,↓reduceIte,model_red]
    exact fit.red.symm
  · simp only [moved,add_sub_cancel,Split.sample,↓reduceIte,model_blue]
    exact fit.blue.symm

namespace Cluster
variable {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

private theorem error_limit (i : Bool) :
    Tendsto (fun k => (A.test m n (c.φ k)).E i (c.z (c.φ k)).val.1
      (A.mark (c.z (c.φ k)) i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [c.mono.tendsto_atTop.eventually (A.errors_zero m n he)] with k hk
  rw [dist_zero_right]
  exact hk i _ _ ((A.test m n (c.φ k)).stationOf i (c.z (c.φ k))).property

private theorem contact (i : Bool) :
    K.curve (c.t (if i then 5 else 2)) =
      ideal (K.curve (c.t 0)) (K.curve (c.t 3)) (K.curve (c.t 4)) i (A.p m) (A.μ m n)
        (A.factor c.t (c.r i)) := by
  have gap := (c.time_limit 1).sub (c.time_limit 0)
  rw [c.collapse,sub_self] at gap
  have lim := ((moved_cont K (A.R 0).c (A.p m) (A.μ m n) (A.κ m n) i (A.R 0).hc).tendsto _).comp
    ((gap.prodMk_nhds (c.error_limit i)).prodMk_nhds (c.ct.prodMk_nhds (c.cr i)))
  exact (tendsto_nhds_unique
    (((K.continuous.tendsto _).comp (c.time_limit (if i then 5 else 2))).congr
      (fun j => A.moved_hit (c.z (c.φ j)) i)) lim).trans (Sweep.collapsed K _ _ _ _ i c.t (c.r i))

theorem red :
    K.curve (c.t 2) = K.curve (c.t 0) + A.factor c.t (c.r false) •
      ((1 - A.p m) • K.curve (c.t 3) + A.p m • K.curve (c.t 4) - K.curve (c.t 0)) +
      Model.ξ (A.μ m n) (A.factor c.t (c.r false)) • (K.curve (c.t 4) - K.curve (c.t 3)) := by
  simpa only [ideal,outer,transverse,Bool.false_eq_true,↓reduceIte,smul_neg,sub_neg_eq_add]
    using! c.contact false

theorem blue :
    K.curve (c.t 5) = K.curve (c.t 0) + A.factor c.t (c.r true) •
      ((1 - A.p m) • K.curve (c.t 3) + A.p m • K.curve (c.t 4) - K.curve (c.t 0)) -
      Model.ξ (A.μ m n) (A.factor c.t (c.r true)) • (K.curve (c.t 4) - K.curve (c.t 3)) := by
  exact c.contact true

end Cluster
end
end Tame.Ray.Box.ScaleArray

/-! Retain a single ordered pair of signed contacts while the six lifted
times, the two stations, the frame and the rear line all converge. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

/-- The first time is in the unit interval and the last is less than a turn later. -/
theorem clock_bounds {m n k : ℕ} (z : (A.test m n k).S) :
    A.clock6 z ∈ Icc (0 : Fin 6 → ℝ) (fun _ => 3) := by
  have fit := ((A.control.marked _).reg.real _ z.property).fit
  have start : A.clock6 z 0 ∈ Icc (0:ℝ) 1 := z.val.1.1.1.property
  have last : A.clock6 z 5 ≤ 3 := fit.width.le.trans
    ((add_le_add_left start.2 1).trans (by norm_num))
  exact ⟨fun i => start.1.trans (fit.order.monotone (Fin.zero_le i)),
    fun i => (fit.order.monotone (Fin.le_last i)).trans last⟩

/-- Preserve any frequently witnessed extra condition on the signed records.
The finite choices of labels can be fixed before extracting the cluster. -/
theorem subcluster (m n : ℕ) (E : PlaneEquation A.P) (i j : Fin 6) (a b : ℝ)
    (P : ∀ k, (A.test m n k).S → Prop)
    (many : ∃ᶠ k in atTop, ∃ z : (A.test m n k).S, A.Signed E a b i j z ∧ P k z) :
    ∃ c : A.Cluster m n E a b, c.i = i ∧ c.j = j ∧ ∀ k, P (c.φ k) (c.z (c.φ k)) := by
  classical
  let : ∀ k, Nonempty (A.test m n k).S := fun k => by
    obtain ⟨z,_⟩ := A.both (cell m n k) E 1 one_ne_zero
    exact ⟨z⟩
  let z (k) := Classical.epsilon fun w : (A.test m n k).S => A.Signed E a b i j w ∧ P k w
  obtain ⟨f,mono,ok⟩ := extraction_of_frequently_atTop many
  obtain ⟨φ,y,l,sφ,cv,front,rear,W,Z,boundary⟩ := A.control.array_limit A.pos A.small
    m (fun j => Nat.pair n (f j))
    (tendsto_atTop_mono (fun j => Nat.right_le_pair n (f j)) mono.tendsto_atTop)
    (fun k => z (f k))
  have keep (k) : A.Signed E a b i j (z (f k)) ∧ P (f k) (z (f k)) :=
    Classical.epsilon_spec (ok k)
  exact ⟨⟨z,f ∘ φ,mono.comp sφ,i,j,fun k => (keep (φ k)).1,y,cv,l,
    front,rear,W,Z,boundary⟩,rfl,rfl,fun k => (keep (φ k)).2⟩

end
end Tame.Ray.Box.ScaleArray

/-! The two chosen labels cannot be exactly the pair lost in the
front collapse. A signed height in the closure of a strict side
forces genuine activity at the corresponding point of the knot. -/
namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section

theorem side_active {K : Knot} {P : Set Space} (hp : IsClosed P) (E : PlaneEquation P)
    {s t : ℝ} (on : K.curve t ∈ P)
    (sign : Displacement.upAt (fun u => s * (E.H (K.curve u) - E.d)) t) :
    K.curve t ∈ K.activeImage P := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp]
  refine ⟨on,?_⟩
  intro h
  obtain ⟨v,hv,gt⟩ := mem_closure_iff.mp sign _ isOpen_interior h
  have inside : K.curve v ∈ P := (interior_subset (s := K.curve ⁻¹' P)) hv
  rw [E.plane] at inside
  change 0 < s * (E.H (K.curve v) - E.d) at gt
  simp only [show E.H (K.curve v) = E.d from inside, sub_self, mul_zero,lt_self_iff_false] at gt

theorem SparseSix.excludes {K : Knot} {t : Fin 6 → ℝ} {P : Set Space}
    (sp : SparseSix K t P) {i j : Fin 6} (distinct : i ≠ j)
    (ai : K.curve (t (modelToCyclic i)) ∈ K.activeImage P)
    (aj : K.curve (t (modelToCyclic j)) ∈ K.activeImage P)
    (u : Fin 6) (hi : u ≠ modelToCyclic i) (hj : u ≠ modelToCyclic j) :
    K.curve (t u) ∉ K.activeImage P := by
  obtain ⟨_,_,_,cover⟩ := sp
  obtain ⟨l,rfl⟩ := Finite.surjective_of_injective modelToCyclic_injective u
  intro act
  have left := cover i ai
  have right := cover j aj
  have other := cover l act
  grind only

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem active_pair (k : ℕ) :
    K.curve (A.clock6 (c.z (c.φ k)) (modelToCyclic c.i)) ∈ K.activeImage A.P ∧
    K.curve (A.clock6 (c.z (c.φ k)) (modelToCyclic c.j)) ∈ K.activeImage A.P := by
  obtain ⟨inside,_,si,sj⟩ := c.signed k
  have on := ((A.pin.universal _ E).1 (c.z (c.φ k)) inside).1
  exact ⟨side_active E.closed E (on _) si,side_active E.closed E (on _) sj⟩

theorem other_interior (k : ℕ) (u : Fin 6) (hi : u ≠ modelToCyclic c.i)
    (hj : u ≠ modelToCyclic c.j) {t : ℝ}
    (eq : K.curve t = K.curve (A.clock6 (c.z (c.φ k)) u)) :
    t ∈ interior (K.curve ⁻¹' A.P) := by
  obtain ⟨on,sp⟩ := (A.pin.universal _ E).1 (c.z (c.φ k)) (c.signed k).1
  obtain ⟨si,sj⟩ := c.active_pair k
  apply flat_of_inactive E.closed
  · rw [eq]; exact on _
  rw [eq]
  exact sp.excludes (c.signed k).2.1.ne si sj u hi hj

open Model

def exception : Prop :=
  K.curve (c.t 0) ∈ through K c.l ∧ Rear.BoundaryStraddling K L c.x c.l

theorem limiting_signs :
    c.i < c.j ∧
    Displacement.upAt (fun t => (a * orient c.i) * (E.H (K.curve t) - E.d))
      (c.t (modelToCyclic c.i)) ∧
    Displacement.upAt (fun t => (other * orient c.j) * (E.H (K.curve t) - E.d))
      (c.t (modelToCyclic c.j)) :=
  ⟨(c.signed 0).2.1,
    isClosed_closure.mem_of_tendsto (c.time_limit _) (Eventually.of_forall fun k => (c.signed k).2.2.1),
    isClosed_closure.mem_of_tendsto (c.time_limit _) (Eventually.of_forall fun k => (c.signed k).2.2.2)⟩

end ScaleArray.Cluster
end
end Tame.Ray.Box
end

/-! ## LineFreedom -/
section

/-! In a collinear limit two different frame contacts straddle the line.
Every position other than the two selected labels is approachable by
points off the line that have planar neighborhoods. -/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem off_line {P : Set Space} {l : LineParam}
    (good : through K l ∉ rationalLines K) {t : ℝ} (inside : t ∈ interior (K.curve ⁻¹' P)) :
    t ∈ closure (interior (K.curve ⁻¹' P) \ K.curve ⁻¹' through K l) := by
  apply mem_closure_iff.mpr
  intro s hs h
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hs.inter isOpen_interior).mem_nhds ⟨h,inside⟩)
  obtain ⟨u,tu,ub⟩ := exists_between hb
  by_contra no
  apply good
  apply rational_of_arc K l tu
  intro v hv
  have near := sub ⟨ha.trans_le hv.1,hv.2.trans_lt ub⟩
  exact by_contra fun out => no ⟨v,near.1,near.2,out⟩

def across (y : Space) : Prop :=
  y ∈ through K c.l ∧ y ∉ K.activeImage A.P ∧
    ∃ (t : ℝ) (X : Space), K.curve t = y ∧ X ∈ through K c.l ∧ X ≠ y ∧
      Rear.Straddles K A.P X t

def freeLine : Prop :=
  c.exception ∧
  (∃ i j : Fin 4, vertices K 0 c.x i ≠ vertices K 0 c.x j ∧
    c.across (vertices K 0 c.x i) ∧ c.across (vertices K 0 c.x j)) ∧
  (∀ u : Fin 6, u ≠ modelToCyclic c.i → u ≠ modelToCyclic c.j →
    c.t u ∈ closure (interior (K.curve ⁻¹' A.P) \ K.curve ⁻¹' through K c.l))

theorem movable (exc : c.exception) (u : Fin 6) (hi : u ≠ modelToCyclic c.i)
    (hj : u ≠ modelToCyclic c.j) :
    c.t u ∈ closure (interior (K.curve ⁻¹' A.P) \ K.curve ⁻¹' through K c.l) := by
  apply isClosed_closure.mem_of_tendsto (c.time_limit u)
  apply Eventually.of_forall
  intro k
  exact off_line exc.2.good (c.other_interior k u hi hj rfl)

theorem free_of_exception (exc : c.exception) : c.freeLine := by
  have mem (i) : vertices K 0 c.x i ∈ through K c.l := by
    fin_cases i
    · rw [c.frame_points]
      exact exc.1
    · rw [c.frame_points]
      change K.curve (c.t 1) ∈ through K c.l
      rw [c.collapse]
      exact exc.1
    · exact c.W
    · exact c.Z
  have ac (i j) (ne : vertices K 0 c.x i ≠ vertices K 0 c.x j)
      (h : Rear.Straddles K A.P (vertices K 0 c.x j) (clock 0 c.x i)) :
      c.across (vertices K 0 c.x i) :=
    ⟨mem i,by rw [← clock_vertices]; exact h.inactive,_,_,clock_vertices K 0 c.x i,mem j,ne.symm,h⟩
  have cross (i j) (ne : vertices K 0 c.x i ≠ vertices K 0 c.x j) :
      c.across (vertices K 0 c.x i) ∨ c.across (vertices K 0 c.x j) := by
    have on (v) : vertices K 0 c.x v ∈ A.P := by rw [c.frame_points]; exact c.on_plane _
    exact (exc.2.crosses A.P A.pin.listed i j ne (on i) (on j)).imp (ac i j ne) (ac j i ne.symm)
  refine ⟨exc,?_,c.movable exc⟩
  obtain ⟨h02,h23,h34,h45,h50⟩ := c.order
  have lt := h02.trans h23
  have last := h45.trans h50
  have pq : vertices K 0 c.x 0 ≠ vertices K 0 c.x 2 := by
    rw [c.frame_points,c.frame_points]
    exact knot_distinct K lt (h34.trans last)
  have pr : vertices K 0 c.x 0 ≠ vertices K 0 c.x 3 := by
    rw [c.frame_points,c.frame_points]
    exact knot_distinct K (lt.trans h34) last
  have qr : vertices K 0 c.x 2 ≠ vertices K 0 c.x 3 := by
    rw [c.frame_points,c.frame_points]
    exact knot_distinct K h34 (last.trans (add_lt_add_left lt _))
  rcases cross _ _ pq with hp|hq
  · rcases cross _ _ qr with hq|hr
    · exact ⟨0,2,pq,hp,hq⟩
    · exact ⟨0,3,pr,hp,hr⟩
  · rcases cross _ _ pr with hp|hr
    · exact ⟨0,2,pq,hp,hq⟩
    · exact ⟨2,3,qr,hq,hr⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
end

/-! ## Lateral -/
section

/-! A single defining coordinate on the plane for the limiting line. -/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

structure Lateral where
  F : Space →ₗ[ℝ] ℝ
  d : ℝ
  zero : ∀ y ∈ through K c.l, F y = d
  exact_on : ∀ y ∈ A.P, F y = d → y ∈ through K c.l
  nontrivial : ∃ y ∈ A.P, F y ≠ d
  vanishes : ∀ j, F (K.curve (c.t j)) = d

theorem lateral (exc : c.freeLine) : Nonempty c.Lateral := by
  obtain ⟨i,j,ne,ai,aj⟩ := exc.2.1
  have on (v) : vertices K 0 c.x v ∈ A.P := by rw [c.frame_points]; exact c.on_plane _
  let X := vertices K 0 c.x i
  let Y := vertices K 0 c.x j
  have axis : axisLine X (Y-X) = through K c.l :=
    chord_line (A := K.curve c.l.1) (V := c.l.2) ai.1 aj.1 ne
  obtain ⟨F,h,⟨C,hC,nC⟩,ker⟩ := E.lateral (on i) (E.diff (on i) (on j)) (sub_ne_zero.mpr ne.symm)
  have zero (y) (hy : y ∈ through K c.l) : F y = F X := by
    rw [← axis] at hy
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (show y-X ∈ Submodule.span ℝ {Y-X} from hy)
    rw [← sub_eq_zero,← map_sub,← hr,map_smul,h,smul_zero]
  have exact_on (y) (hy : y ∈ A.P) (h : F y = F X) : y ∈ through K c.l := by
    rw [← axis]
    apply ker _ (E.diff (on i) hy)
    rw [map_sub,h,sub_self]
  have nc : F C ≠ F X := fun e => nC (by rw [map_sub,e,sub_self])
  have h0 := zero _ exc.1.1
  have h3 : F (K.curve (c.t 3)) = F X := zero _ ((c.frame_points 2) ▸ c.W)
  have h4 : F (K.curve (c.t 4)) = F X := zero _ ((c.frame_points 3) ▸ c.Z)
  refine ⟨⟨F,F X,zero,exact_on,⟨C,hC,nc⟩,?_⟩⟩
  intro j
  fin_cases j
  · exact h0
  · change F (K.curve (c.t 1)) = _
    rw [c.collapse,h0]
  · change F (K.curve (c.t 2)) = _
    rw [c.red]
    simp only [map_add,map_sub,map_smul,smul_eq_mul,h0,h3,h4]
    ring
  · exact h3
  · exact h4
  · change F (K.curve (c.t 5)) = _
    rw [c.blue]
    simp only [map_add,map_sub,map_smul,smul_eq_mul,h0,h3,h4]
    ring

end
end Tame.Ray.Box.ScaleArray.Cluster
end

/-! ## ArmEndDef -/
section

/-!
# Final signs of an arm

For traversal from a point outside a planar section to a point of that
section, an available incoming sign recurs in every final approach to
the section. An intermediate contact with the opposite departure either leaves room for such a
marker, or is approached by that sign itself. In the latter case any
opposite sign must approach it from the side away from the final point.
-/
namespace Tame.Ray.Box
open Set Filter Topology

def ArmEnd (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (J : Set Space) (rev : Bool) : Prop :=
  ∀ x q y : ℝ, (if rev then y < q ∧ q < x ∧ x < y+1 else x < q ∧ q < y ∧ y < x+1) →
    K.curve x ∉ J → K.curve y ∈ J →
    (∃ m ∈ uIoo x y, d < H (K.curve m)) ∧
    ((∃ᶠ m in 𝓝 q, H (K.curve m) < d) →
      (∃ m ∈ uIoo q y, d < H (K.curve m)) ∨
      ((∃ᶠ m in 𝓝 q, d < H (K.curve m)) ∧
        (∃ᶠ m in 𝓝 q, q ∈ uIoo y m ∧ H (K.curve m) < d)))

theorem SectionInterval.outside {K : Knot} {P I J : Set Space}
    (hi : SectionInterval K P I) (hj : SectionInterval K P J) (ne : I ≠ J)
    {X : Space} (hx : X ∈ I) : X ∉ J := by
  exact fun hy => ne ((hi.join hx).trans (hj.join hy).symm)

end Tame.Ray.Box
end

/-! ## ArmEndBase -/
section

/-! Final sections of an arm can be lifted through any fixed endpoint.
The sign at the incoming side lifts with the interval. -/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {K : Knot} {P J : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}

namespace SectionInterval

theorem lift_between (sj : SectionInterval K P J) (hp : IsClosed P) {z y : ℝ}
    (hz : K.curve z ∈ J) (hy : K.curve y ∈ J) :
    ∃ s, K.curve s = K.curve y ∧ ∀ u ∈ uIcc z s, K.curve u ∈ J := by
  rw [sj.join hz] at hy
  obtain ⟨s,eq,on⟩ := K.section_interval hp (sj.on_plane hz) hy
  exact ⟨s,eq,sj.inside hz on⟩

end SectionInterval

/-- A sign in every neighborhood of a terminal contact, on the incoming side. -/
def Incoming (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d a : ℝ) (rev : Bool) : Prop :=
  ∃ᶠ s in 𝓝 a, (if rev then a < s else s < a) ∧ d < H (K.curve s)

namespace Incoming
variable {a s y : ℝ} {rev : Bool}

theorem shift (h : Incoming K H d a rev) (eq : K.curve s = K.curve y) :
    Incoming K H d (a + (y-s)) rev ∧ ∀ u : ℝ, K.curve (u + (y-s)) = K.curve u := by
  have period := period_of_curve_eq eq
  refine ⟨?_,period⟩
  have cv : Tendsto (fun t => t + (y-s)) (𝓝 a) (𝓝 (a+(y-s))) :=
    (continuous_id.add continuous_const).tendsto a
  intro bad
  obtain ⟨u,⟨left,pos⟩,no⟩ := (h.and_eventually (cv.eventually bad)).exists
  exact no ⟨by simpa using left,by rwa [period]⟩

theorem final_arc (h : Incoming K H d a rev) (sj : SectionInterval K P J)
    (hp : IsClosed P) (eq : P = {x | H x = d})
    (ha : K.curve a ∈ J) (hy : K.curve y ∈ J) :
    ∃ b, Incoming K H d b rev ∧ (if rev then y ≤ b else b ≤ y) ∧
      ∀ u ∈ uIcc b y, K.curve u ∈ J := by
  obtain ⟨s,es,arc⟩ := sj.lift_between hp ha hy
  have ord : if rev then s ≤ a else a ≤ s := by
    cases rev
    · simp only [Bool.false_eq_true,↓reduceIte]
      by_contra! bad
      obtain ⟨u,⟨left,pos⟩,right⟩ := (h.and_eventually (lt_mem_nhds bad)).exists
      have ht := sj.on_plane (arc u (by rw [uIcc_of_ge bad.le]; exact ⟨right.le,le_of_lt left⟩))
      rw [eq] at ht
      exact pos.ne' ht
    · simp only [↓reduceIte]
      by_contra! bad
      obtain ⟨u,⟨left,pos⟩,right⟩ := (h.and_eventually (gt_mem_nhds bad)).exists
      have ht := sj.on_plane (arc u (by rw [uIcc_of_le bad.le]; exact ⟨le_of_lt left,right.le⟩))
      rw [eq] at ht
      exact pos.ne' ht
  obtain ⟨hb,period⟩ := h.shift es
  refine ⟨_,hb,?_,?_⟩
  · cases rev <;> simp only [Bool.false_eq_true,↓reduceIte] at ord ⊢ <;> linarith
  intro u hu
  rw [← show u-(y-s)+(y-s) = u from sub_add_cancel _ _,period]
  apply arc
  rw [mem_uIcc] at hu ⊢
  rcases hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨by linarith,by linarith⟩
  exact Or.inr ⟨by linarith,by linarith⟩

end Incoming
end
end Tame.Ray.Box
end

/-! ## StrongGrid -/
section

/-!
# A single grid for all connected sets through covered frames

The path visits each requested test at an interior time. Every continuum
in the sweep with one covered physical frame lies in a single listed
section. The witness and the plane may depend on the continuum.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot}

theorem Marked.covered {R : ConeTest K} (h : Marked R) : R.B ⊆ Covered K := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨P,hp,on,_⟩ := h.reg.sparse z hz
  exact covered_iff.mpr ⟨P,hp,carries_of_six (z := z) on⟩

theorem strong_grid (D : ConeTest K) (f : Schedule D.τ) {lo hi : ℝ} {T : ℕ → PairLevel}
    (cases : ∀ l ∈ levelsIn lo hi, ∀ z ∈ (D.vary f l).S, GridCases K D.hw D.hs z.1)
    {s : Finset ℕ} (m : s) (hT : ∀ n : s, T n ∈ levelsIn lo hi)
    (ctrl : GridControl K D.hw D.hs T D.C) :
    ∃ (G : Time → PairLevel) (t : s → Time),
      Continuous G ∧ (∀ u i, G u i ∈ Icc lo hi) ∧
      (∀ n, (t n).val ∈ Ioo (0:ℝ) 1) ∧ (∀ n, G (t n) = T n) ∧
      ∀ C ⊆ D.sweep f G, IsCompact C → IsConnected C →
        (∃ q ∈ C, q.2 ∈ Covered K) →
        ∃ P ∈ Support.planes K, Prod.snd '' C ⊆ InSection K P := by
  obtain ⟨G,cg,lg,visit,grid⟩ := grid_path (fun n : s => T n) hT m
  choose t ht hit using visit
  refine ⟨G,t,cg,lg,ht,hit,?_⟩
  rintro C sub compact connected ⟨q,hq,covered⟩
  let V := Prod.snd '' C
  have cv : IsCompact V := compact.image continuous_snd
  have con : IsConnected V := connected.image _ continuous_snd.continuousOn
  have anchor : ∃ v ∈ V, v ∈ Covered K := ⟨q.2,mem_image_of_mem _ hq,covered⟩
  have lifts (v) (hv : v ∈ V) :
      ∃ a, ∃ z ∈ (D.vary f (G a)).S, vertices K D.w z.1 = v := by
    obtain ⟨y,hy,rfl⟩ := hv
    obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := sub hy
    exact ⟨y.1,z,hz,e⟩
  have casesV : ∀ v ∈ V, ∃ x : FrameBase D.τ, vertices K D.w x = v ∧ GoodRear K D.hw D.hs x ∧
      (¬ CollinearFrame K D.hw D.hs x → v ∈ Covered K) ∧
      (CollinearFrame K D.hw D.hs x → CompletedForward K D.hw D.hs x ∧ AtMostOne K v) := by
    intro v hv
    obtain ⟨a,z,hz,e⟩ := lifts v hv
    obtain ⟨away,line⟩ := cases _ (lg a) z hz
    obtain ⟨n,i,hi⟩ := grid a
    obtain ⟨g,one⟩ := ctrl n i z.1 ((hz.1 i).trans hi)
    refine ⟨z.1,e,g,fun off => e ▸ away off,?_⟩
    intro cf
    have co := line cf
    exact ⟨co,e ▸ one co⟩
  obtain ⟨P,p,inc⟩ := across_grid_frames cv con anchor casesV
  refine ⟨P,p,?_⟩
  intro v hv j
  obtain ⟨a,z,_,rfl⟩ := lifts v hv
  exact ⟨vertices_mem K D.w z.1 j,inc _ hv j⟩

end
end Tame.Ray.Box
end

/-! ## ConeFormula -/
section

/-!
# The signed displacement identity for nearby shifted hits

Strictness at the limiting record removes both cutoffs in a neighbourhood.
At a shifted hit, the difference between the frame evaluation and the curve
point is exactly the prescribed displacement, with its original sign.
-/
namespace Tame.Ray.Box.ConeTest
open Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem distAt_ne (i : Bool) {z : TestPoint D.τ} (h : z ∈ D.S) : D.distAt i z ≠ 0 := by
  obtain ⟨_,_,_,hr,hs,_⟩ := h
  have hv : 0 ≤ D.value i z := by cases i; exact hr.1; exact hs.1
  exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg hv (le_max_of_le_left D.hc.le))).ne'

/-- The two frame defects determine the mixture, with or without corrections. -/
theorem mix_hits (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (F : Field)
    (P : Fin 6 → Space) (z : TestPoint D.τ) {e : ℝ} (he : e ≠ 0)
    (red : Lift.frameMap (P 0) (P 1) (P 3) (P 4) D.p (Lift.toSpace (D.sample false z)) -
      e • F false (vertices K D.w z.1,D.value false z) = P 2)
    (blue : Lift.frameMap (P 0) (P 1) (P 3) (P 4) D.p (Lift.toSpace (D.sample true z)) -
      e • F true (vertices K D.w z.1,D.value true z) = P 5) :
    Displacement.mix (D.cols z) (fun k => (H (P (modelToCyclic k)) - d) / e) =
      D.target H F z := by
  have defect {s t y : Space} {b : ℝ} (eq : s - e • y = t) :
      (H s - H t) / (b * e) = H y / b := by
    rw [← eq,map_sub,map_smul,smul_eq_mul,sub_sub_cancel,mul_comm e]
    exact mul_div_mul_right _ _ he
  exact (signedCols_mix P H d D.p (D.distAt false z) (D.distAt true z) e
    (D.sample false z) (D.sample true z)).trans (Prod.ext (defect red) (defect blue))

theorem shifted_mix (F : Field) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) {z₀ : TestPoint D.τ}
    (r : D.Real z₀) (s : D.strict z₀) :
    ∀ᶠ z in 𝓝 z₀, ∀ ε : ℝ, 0 < ε → z ∈ D.shifted F ε →
      Displacement.mix (D.cols z) (fun k => (H (K.curve (D.time z k)) - d) / ε) =
        D.target H F z := by
  filter_upwards [StrictAt.eventually_pair s D.ht D.hc D.he D.ce r] with z eq
  rintro ε he ⟨_,_,_,_,_,red,blue,_⟩
  rw [moved, eq.1] at red
  rw [moved, eq.2] at blue
  exact D.mix_hits H d F (fun i => K.curve (timesOf D.hw D.hs z i)) z he.ne' red blue

end
end Tame.Ray.Box.ConeTest
end

/-! ## ConeLimit -/
section

/-! The cone of a limiting record on the given embedded curve.
The two independent active columns control the normalized heights.
There is no estimate on the rate of convergence of the six times. -/
namespace Tame.Ray.Box.ConeTest
open Displacement Filter Topology Set Split
noncomputable section

variable {K : Knot} (D : ConeTest K)

theorem target_cont_at (H : Space →ₗ[ℝ] ℝ) (F : Field) (cf : ∀ i, Continuous (F i))
    {z : TestPoint D.τ} (hz : z ∈ D.S) : ContinuousAt (D.target H F) z := by
  have cx := (vertices_continuous K D.w (τ := D.τ)).comp
    (continuous_fst (X := FrameBase D.τ) (Y := Time × Time × ℝ × ℝ))
  have cont (i : Bool) := (H.continuous_of_finiteDimensional.comp
    ((cf i).comp (cx.prodMk (D.value_cont i)))).continuousAt (x := z)
  exact ((cont false).div (D.distAt_cont false).continuousAt (D.distAt_ne false hz)).prodMk_nhds
    ((cont true).div (D.distAt_cont true).continuousAt (D.distAt_ne true hz))

theorem cone_of_shifted (F : Field) (cf : ∀ i, Continuous (F i))
    {P : Set Space} (A : PlaneEquation P) {x : D.S}
    (r : D.Real x.val) (s : D.strict x.val)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P)
    {u : ℕ → ℝ} {z : ℕ → TestPoint D.τ}
    (pos : ∀ j, 0 < u j) (tz : Tendsto z atTop (𝓝 x.val))
    (eq : ∀ j, z j ∈ D.shifted F (u j)) :
    D.cone A.H A.d x.val (D.target A.H F x.val) := by
  let height := fun t => A.H (K.curve t) - A.d
  refine inCone_of_scaled_records (l := atTop (α := ℕ))
    (r := fun j => D.cols (z j)) (v := fun j => D.target A.H F (z j))
    (h := fun j k => height (D.time (z j) k)) (δ := u)
    (fun k => (D.cols_cont_at r k).tendsto.comp tz)
    ((D.target_cont_at A.H F cf x.property).tendsto.comp tz)
    (cone_two_active A.plane on sp)
    (D.cols_independent r) ?_ (Eventually.of_forall pos) ?_
  · rw [eventually_all]
    intro k
    exact (((D.time_cont k).tendsto x.val).comp tz).eventually
      (eventually_allowed_at height (D.time x.val k))
  · exact (tz.eventually (D.shifted_mix F A.H A.d r s)).mono
      (fun j h => h (u j) (pos j) (eq j))

end
end Tame.Ray.Box.ConeTest
end

/-! ## ReflectSparse -/
section

/-!
# Exact vanishing for ordinary and reflected records

The neighborhood is uniform over all sign choices at all six positions.
Only the zero set of each height enters the proof.
-/
namespace Tame.Displacement
open Set Filter Topology
noncomputable section

theorem vanishing_pair {r : Columns} {i j : Vertex} {q : Heights} (ne : i ≠ j)
    (d : det (r i) (r j) ≠ 0) (support : ∀ k, q k ≠ 0 → k = i ∨ k = j)
    (zero : mix r q = 0) : ∀ k, q k = 0 := by
  let p (k : Vertex) := k = i ∨ k = j
  have cov : Covers p p i j := fun _ h => h.elim id id
  have al : ∀ k, Allowed (p k) (p k) (q k) :=
    fun k => ⟨fun a => support k a.ne',fun a => support k a.ne⟩
  rw [mix_eq_pair ne cov r al] at zero
  obtain ⟨qi,qj⟩ := cramer_unique d zero
  intro k
  by_contra nk
  rcases support k nk with rfl | rfl
  · exact nk (by simpa [det] using qi.symm)
  exact nk (by simpa [det] using qj.symm)

end
end Tame.Displacement

namespace Tame.Ray.Box.ConeTest
open Displacement Filter Topology Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K) {P : Set Space} {x : D.S}

/-- Near a sparse record the same pair of columns still determines both
possibly nonzero heights, even when the frame has been corrected. -/
theorem near_zero (real : D.Real x.val) (sp : SparseSix K (timesOf D.hw D.hs x.val) P) :
    ∀ᶠ z in 𝓝 x.val, ∀ h : Heights,
      (∀ i, K.curve (D.time x.val i) ∉ K.activeImage P → h i = 0) →
      mix (D.cols z) h = 0 → ∀ i, h i = 0 := by
  obtain ⟨i,j,ne,cov⟩ := sp
  have indep := (det_tendsto (D.cols_cont_at real i).tendsto
    (D.cols_cont_at real j).tendsto).eventually_ne (D.cols_independent real i j ne)
  filter_upwards [indep] with z ind h vanish zero
  exact vanishing_pair ne ind (fun k nz => cov k (by_contra fun off => nz (vanish k off))) zero

theorem inactive_heights (E : PlaneEquation P)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) :
    ∀ᶠ z in 𝓝 x.val, ∀ i, K.curve (D.time x.val i) ∉ K.activeImage P →
      E.H (K.curve (D.time z i)) - E.d = 0 := by
  simp only [eventually_all]
  intro i off
  have f := flat_of_inactive E.closed (on (modelToCyclic i)) off
  filter_upwards [((D.time_cont i).tendsto x.val).eventually
    (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp f))] with z m
  have p : K.curve (D.time z i) ∈ P := m
  rw [E.plane] at p
  exact sub_eq_zero.mpr p

theorem near_plane (E : PlaneEquation P) (reg : D.Regular)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P) :
    ∀ᶠ z in 𝓝 x.val, z ∈ D.S → ∀ i, K.curve (timesOf D.hw D.hs z i) ∈ P := by
  have real := reg.real _ x.property
  filter_upwards [D.near_zero (x := x) real sp,D.inactive_heights (x := x) E on,
    D.shifted_mix (fun _ _ => 0) E.H E.d real (reg.interior _ x.property)] with z rigid vanish hit hz i
  have sol : z ∈ D.shifted (fun _ _ => 0) 1 := by
    simpa only [S,RawTest,shifted,contactSet,moved,smul_zero,sub_zero] using hz
  have eq : mix (D.cols z) (fun k => E.H (K.curve (D.time z k)) - E.d) = 0 := by
    simpa only [div_one,target,map_zero,zero_div,Prod.mk_zero_zero] using hit _ one_pos sol
  obtain ⟨k,rfl⟩ := (Finite.surjective_of_injective modelToCyclic_injective) i
  rw [E.plane]
  exact sub_eq_zero.mp (rigid _ vanish eq k)

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongAnchor -/
section

/-!
# A finite list of common sections

One finite cover records both the supporting plane and a component
containing a frame vertex in its relative interior along the curve.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model Metric
noncomputable section
variable {K : Knot} {D : ConeTest K}

def sectionBox (I : Set Space) : Set FourPoints := {v | ∀ i, v i ∈ I}

theorem sectionBox_compact {P I : Set Space} (sec : SectionInterval K P I) (hp : IsClosed P) :
    IsCompact (sectionBox I) :=
  isCompact_pi_infinite fun _ => (knot_compact K).of_isClosed_subset (sec.isClosed hp)
    (sec.subset.trans inter_subset_left)

theorem Marked.unique_plane (h : Marked D) {Q : Set Space}
    (hp : P ∈ Support.planes K) (hq : Q ∈ Support.planes K)
    {v : FourPoints} (hv : v ∈ D.B) (pv : v ∈ InPlane P) (qv : v ∈ InPlane Q) : P = Q := by
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hv
  exact unique_carrier (h.reg.good _ hz) (h.one _ hz) hp hq pv qv

theorem Marked.all_on (h : Marked D) (hp : P ∈ Support.planes K)
    (z : D.S) (on : (D.base z).val ∈ InPlane P) :
    (∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P) ∧ SparseSix K (timesOf D.hw D.hs z.val) P := by
  obtain ⟨Q,hq,six,sp⟩ := h.reg.sparse _ z.property
  have e := h.unique_plane hp hq (D.base z).property on (carries_of_six (z := z.val) six)
  subst Q
  exact ⟨six,sp⟩

private theorem Marked.anchors (h : Marked D) :
    ∃ L : Set (Set Space × ℝ), L.Finite ∧ (∀ q ∈ L, q.1 ∈ Support.planes K) ∧
      ∀ P ∈ Support.planes K, ∀ v ∈ D.B, v ∈ InPlane P →
        ∃ r, (P,r) ∈ L ∧ ∃ j, v j ∈ connectedComponentIn (range K.curve ∩ P) (K.curve r) := by
  let t := timesOf (τ := D.τ) D.hw D.hs
  let labels := {q : Set Space × ℝ | q.1 ∈ Support.planes K ∧ K.curve q.2 ∈ q.1}
  let patch (q : Set Space × ℝ) := interior {z | z ∈ D.S →
    (∀ i, K.curve (t z i) ∈ q.1) ∧
    ∃ j, t z (frameIndex j) ∈ connectedComponentIn (K.curve ⁻¹' q.1) q.2}
  have cover : D.S ⊆ ⋃ q ∈ labels, patch q := by
    intro z hz
    obtain ⟨P,p,on,sp⟩ := h.reg.sparse z hz
    obtain ⟨E⟩ := plane_equation (K:=K) ⟨P,p⟩
    have hit : ∃ j, K.curve (t z (frameIndex j)) ∉ K.activeImage P := by
      obtain ⟨i,j,_,cov⟩ := sp
      have pick : ∀ i j : Fin 6, ∃ k : Fin 4, ∃ u, modelToCyclic u = frameIndex k ∧ u ≠ i ∧ u ≠ j :=
        by decide
      obtain ⟨k,u,eq,ui,uj⟩ := pick i j
      exact ⟨k,fun h => (cov u (by rwa [eq])).elim ui uj⟩
    obtain ⟨j,hj⟩ := hit
    have flat := flat_of_inactive (listed_closed p) (on (frameIndex j)) hj
    have keep := connectedComponentIn_mem_nhds (mem_interior_iff_mem_nhds.mp flat)
    have cont := (continuous_apply (frameIndex j)).comp (timesOf_cont (τ := D.τ) D.hw D.hs)
    refine mem_iUnion₂.mpr ⟨(P,t z (frameIndex j)),⟨p,on _⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [D.near_plane (x := ⟨z,hz⟩) E h.reg on sp,
      (cont.tendsto z).eventually (Filter.eventually_mem_set.mpr keep)] with y stay m hy
    exact ⟨stay hy,j,m⟩
  obtain ⟨L,sub,fin,all⟩ := D.compact.elim_finite_subcover_image (fun _ _ => isOpen_interior) cover
  refine ⟨L,fin,fun _ hq => (sub hq).1,?_⟩
  rintro P hp _ ⟨_,⟨z,hz,rfl⟩,rfl⟩ v
  obtain ⟨⟨Q,r⟩,hq,loc⟩ := mem_iUnion₂.mp (all hz)
  have hp' : Q ∈ Support.planes K := (sub hq).1
  obtain ⟨on,j,hj⟩ := interior_subset loc hz
  have e := h.unique_plane hp' hp (D.base ⟨z,hz⟩).property (carries_of_six (z := z) on) v
  subst P
  refine ⟨r,hq,j,?_⟩
  rw [← six_frame K D.hw D.hs z.1 z.2.1 z.2.2.1 j,K.section_lift (listed_closed hp') (sub hq).2]
  exact mem_image_of_mem K.curve hj

theorem Marked.strongPlanes (h : Marked D) :
    ∃ L : Set (Set Space), L.Finite ∧ L ⊆ Support.planes K ∧
      ∀ P ∈ Support.planes K, ∀ v ∈ D.B, v ∈ InPlane P → P ∈ L := by
  obtain ⟨L,fin,sub,all⟩ := h.anchors
  refine ⟨_,fin.image Prod.fst,image_subset_iff.mpr sub,?_⟩
  intro P hp v hv on
  obtain ⟨r,hr,_⟩ := all P hp v hv on
  exact ⟨(P,r),hr,rfl⟩

theorem Marked.sections_finite (h : Marked D) :
    {I : Set Space | ∃ P ∈ Support.planes K, SectionInterval K P I ∧
      (D.B ∩ sectionBox I).Nonempty}.Finite := by
  obtain ⟨L,fin,_,all⟩ := h.anchors
  apply (fin.image (fun q => connectedComponentIn (range K.curve ∩ q.1) (K.curve q.2))).subset
  rintro I ⟨P,hp,si,v,hv,m⟩
  obtain ⟨r,hr,j,hj⟩ := all P hp v hv (fun i => si.on_plane (m i))
  exact ⟨(P,r),hr,(connectedComponentIn_eq hj).trans (si.join (m j)).symm⟩

end
end Tame.Ray.Box
end

/-! ## StrongPatchDef -/
section
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot}

structure Removed (D : ConeTest K) (Z : Set FourPoints) : Prop where
  compact : IsCompact Z
  saturated : ∀ Q ∈ Support.planes K, ∀ C ⊆ InSection K Q, IsConnected C →
    (C ∩ (D.B ∩ Z)).Nonempty → Disjoint C (D.B \ Z)
  remove : ∃ F : Field, (∀ i, Continuous (F i)) ∧
    (∀ i v, ∀ r ∈ Icc 0 (lastStation K), ‖F i (v,r)‖ ≤ D.η / 2) ∧
    (∀ i v, v ∉ Z → ∀ r, F i (v,r) = 0) ∧
    ∀ z ∈ D.shifted F 1, vertices K D.w z.1 ∉ Z

theorem Removed.closed {D : ConeTest K} {Z : Set FourPoints} (r : D.Removed Z) :
    IsClosed (D.B \ Z) := by
  obtain ⟨F,cf,_,off,avoid⟩ := r.remove
  -- On the original base, the remainder is exactly the common zero
  -- set of the field. A zero in Z would still solve the displaced test.
  apply isClosed_of_closure_subset
  intro v hv
  have eq (i t) : F i (v,t) = 0 :=
    closure_minimal (s := D.B \ Z) (t := {x : FourPoints | F i (x,t) = 0})
      (fun x h => off i x h.2 t)
      (isClosed_eq ((cf i).comp (continuous_id.prodMk continuous_const)) continuous_const) hv
  have mem : v ∈ D.B := closure_minimal sdiff_subset D.bcompact.isClosed hv
  refine ⟨mem,?_⟩
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := mem
  rw [← D.shifted_zero F] at hz
  exact avoid z (replaceField hz fun i t => (zero_smul _ _).trans
    ((one_smul _ _).trans (eq i t)).symm)

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongChartsDef -/
section

/-! A controlled family of the original tests, with the stronger
annulus conclusion retained for each finite chart system. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section
def FixedCharts {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K) : Prop :=
  ∀ s : Finset ℕ, s.Nonempty → ∃ (D : ConeTest K) (f : Schedule D.τ) (lo H : ℝ),
    (∀ n, D.η = (R n).η) ∧
    (∀ n : s, T n ∈ levelsIn lo H) ∧
    (∀ n : s, Nonempty (ConeTest.Chart (D.vary f (T n)) (R n))) ∧
    (∀ l ∈ levelsIn lo H, ∀ z ∈ (D.vary f l).S, GridCases K D.hw D.hs z.1) ∧
    GridControl K D.hw D.hs T D.C ∧
    ∀ G : Time → PairLevel, Continuous G → (∀ u i, G u i ∈ Icc lo H) → D.AdjustedMoves f G

end
end Tame.Ray.Box
end

/-! ## StrongSeries -/
section

/-! The chart systems retain spacing and seam periodicity. -/
namespace Tame.Ray.Box
open Set Split Model Lift
noncomputable section
set_option maxHeartbeats 2800000 in
theorem fixed_series_spaced {K : Knot} (h : ManyHits K (Option Bool))
    (no : ¬ Minor.HasCertificate K) (bad : ¬ OpenPairs K) :
    ∃ H a : ℝ, 0 < H ∧ H < 3/4 ∧ 0 < a ∧
    ∀ T : ℕ → PairLevel, Function.Injective T → (∀ n i, T n i ∈ Ioc 0 H) →
    ∀ q : ℕ → Shape, (∀ n, (q n).Safe a) → ∀ budget : ℕ → ℝ, (∀ n, 0 < budget n) →
    ∀ L : Set (Set Space), L.Countable → ∃ R : ℕ → ConeTest K, Controlled T R budget L ∧ FixedCharts T R ∧
      (∀ n i d u, (R n).E i (topEdge d,u) = (R n).E i (bottom d,u)) ∧
      (∀ n, CrossSpacing K (R n).ρ (R n).τ (R n).σ (R n).η) ∧
      ∀ n, (R n).p = (q n).p ∧ (R n).μ = (q n).μ ∧ (R n).κ = (q n).κ := by
  obtain ⟨ρ,hρ,_,τ,σ,m,hits⟩ := h
  have ht := m.tau_pos
  have hσ := m.sigma_pos
  let δ := σ/4
  have he : 0 < δ := div_pos hσ (by norm_num)
  have spare : δ + 2*δ ≤ σ := by
    apply le_trans (b := 2*δ + 2*δ) (add_le_add_left
      (le_mul_of_one_le_left he.le one_le_two) _)
    rw [← two_mul,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
    exact (mul_div_cancel₀ σ (by norm_num : (4:ℝ) ≠ 0)).le
  have pair : 2*δ ≤ σ := (le_add_of_nonneg_left he.le).trans spare
  have smallδ : δ < ρ := ((le_mul_of_one_le_left he.le one_le_two).trans pair).trans_lt
    (m.sigma_small.trans_lt (half_lt_self hρ))
  have cross := m.cross_spacing pair
  have com := (compact_box K τ).inter_right (Inputs.closed_marginSet τ K ht ρ σ)
  obtain ⟨c,hc,uniform⟩ := Inputs.remove_cutoffs τ K ht com
    (fun _ hx => Inputs.valid_marginSet τ K ht hρ hσ hx.2)
  obtain ⟨ε,hε,unit,near⟩ := uniform δ he
  obtain ⟨a,ha,ae,tol,cert⟩ := certified_shapes K ht hρ hc hε
  have htol : ∀ q : Shape, q.Safe a → 0 < tol q := fun q h => (cert q h).1
  let H := ε/2
  have hH : 0 < H := half_pos hε
  have hH' : H < 3/4 := (div_lt_div_of_pos_right unit zero_lt_two).trans (by norm_num)
  refine ⟨H,a,hH,hH',ha,?_⟩
  intro T inj inside q safe budget pos L cl
  let lo (n : ℕ) := min (T n false) (T n true)
  have hlo (n) := lt_min (inside n false).1 (inside n true).1
  have hl (n) : T n ∈ levelsIn (lo n) H := by
    intro i
    refine ⟨?_,(inside n i).2⟩
    cases i
    · exact min_le_left _ _
    exact min_le_right _ _
  choose W hw hs cap signs using fun n => capture_width K ht (hlo n) hH'
  obtain ⟨C,cc,sc,bc,sel,ctrl,compat,miss⟩ :=
    choose_all_grid_weights K ht W hw hs bad T (fun n i => (inside n i).1) L cl
  choose E ce se be sp using fun k => level_selection (σ := σ) K ht (hw k) (hs k)
    (lt_min (htol _ (safe k)) (pos k)) hc (q k).p (q k).μ (q k).κ no (cc k) (sel k)
  have be' (k) : Budget K (E k) (tol (q k)) :=
    fun i x r hr => (lt_min_iff.mp (be k i x r hr)).1
  let R (n : ℕ) : ConeTest K :=
    ⟨τ,W n,ρ,σ,c,δ,(q n).p,(q n).μ,(q n).κ,hw n,hs n,ht,hc,he,E n,ce n,C n,cc n,T n⟩
  have tests (n : ℕ) (q : Shape) (safe : q.Safe a) (E : Errors τ)
      (ce : ∀ i, Continuous (E i).uncurry) (be : Budget K E (tol q))
      (level : PairLevel) (rangeL : level ∈ levelsIn (lo n) H) :
      let D : ConeTest K := { R n with p := q.p, μ := q.μ, κ := q.κ, E := E, ce := ce, level := level }
      ∀ z ∈ D.S, D.strict z ∧ D.Real z ∧ AheadHits K z.1 z.2.1 z.2.2.1 ∧
        ε ≤ timesOf D.hw D.hs z 5 - timesOf D.hw D.hs z 4 := by
    intro D
    obtain ⟨_,le,certificate⟩ := cert q safe
    obtain ⟨hp,_,hm,mp,_⟩ := safe
    rintro ⟨x,a,b,r,s⟩ ⟨levels,gaps,apart,hr,hs',red,blue,pr,ps⟩
    have bounds (i : Bool) : ‖growth K (hw n) (hs n) x i‖ < ε := by
      rw [Real.norm_eq_abs]
      exact small_increase (levels i) (bc n i x) ((hlo n).trans_le (rangeL i).1)
        (rangeL i).2
    have ne := be false x r hr
    have nf := be true x s hs'
    let h := offset (hw n) (hs n) x false
    let j := offset (hw n) (hs n) x true
    let y : Inputs τ := (((x.1,a,b),(h,j),wz K (hw n) (hs n) x,q.κ),(r,s),
      (q.p,q.μ),E false x r,E true x s)
    have pp : ‖q.p‖ < ε := by rw [Real.norm_eq_abs,abs_of_pos hp.1]; exact hp.2.trans_le ae
    have pm : ‖q.μ‖ < ε := by
      rw [Real.norm_eq_abs,abs_of_pos hm]
      exact (le_mul_of_one_le_left hm.le one_le_two).trans_lt
        (mp.trans (hp.2.trans_le ae))
    have size : ‖((q.p,q.μ),E false x r,E true x s)‖ < ε :=
      max_lt (max_lt pp pm) (max_lt (ne.trans_le le) (nf.trans_le le))
    have hy : y ∈ box K τ ∩ Inputs.marginSet τ K ρ σ :=
      ⟨⟨mem_univ _,⟨hr,hs'⟩,by rw [Metric.mem_closedBall,dist_zero_right]; exact (size.trans unit).le⟩,
        anchor_wz K (hw n) (hs n) x,gaps,apart,pr,ps⟩
    have small : ‖Inputs.controls τ K y‖ < ε := max_lt (max_lt (bounds false) (bounds true)) size
    obtain ⟨⟨ha,sep,clear,strict⟩,jb,hit⟩ := near y hy ⟨red,blue⟩ small
    obtain ⟨cr,cb⟩ := lt_min_iff.mp clear
    have counted (i : Bool) : dist (Inputs.contact τ K i y)
        (secant K x.1 (Inputs.radius τ i y)) ≤ δ := by
      rw [← hit i]
      exact (strict i).le
    have forwardPair : AheadHits K x a b :=
      ⟨ahead_of_counted K ht smallδ hr.1 pr (counted false),
        ahead_of_counted K ht smallδ hs'.1 ps (counted true)⟩
    refine ⟨⟨strict false,strict true⟩,⟨gaps,hr,hs',cr,cb,?_⟩,forwardPair,?_⟩
    · exact fit_of_samples (h := h) (j := j) (κ := q.κ) hσ gaps
        (offset_pos (hw n) (hs n) x false) (offset_pos (hw n) (hs n) x true) ha
        ((lt_add_of_pos_right _ hε).trans jb) sep (hit false) (hit true)
        (certificate x.1 h r s hr hs' pr ps _ _ ne nf)
    change ε ≤ x.1.1.val + b.val - (x.1.1.val + x.1.2.val + j.val)
    rw [add_assoc,add_sub_add_left_eq_sub]
    exact (lt_sub_iff_add_lt'.mpr jb).le
  have sol (n : ℕ) := tests n (q n) (safe n) (E n) (ce n) (be' n) (T n) (hl n)
  have marked (n : ℕ) : Marked (R n) := by
    have selected : ∀ z ∈ (R n).S, Selected K (hw n) (hs n) z.1 :=
      fun z hz => sel n z.1 hz.1
    refine ⟨⟨fun z hz => (sol n z hz).2.1,fun z hz => (sol n z hz).1,
      fun z hz => sp n z.1 hz.1 _ _ _ _ (sol n z hz).2.1 (sol n z hz).2.2.1,
      fun z hz => (selected z hz).1⟩,?_,bc n⟩
    intro z hz col
    have co := (grid_cases no (sol n z hz).2.1 (sol n z hz).2.2.1).2 col
    exact (ctrl n n false z.1 (hz.1 false)).2 co
  have charts : FixedCharts T R := by
    intro s ne
    obtain ⟨k,f,bf,levels,into⟩ :=
      shape_patch (σ := σ) (ρ := ρ) ht hc he tol htol q safe T inj lo W hw hs cap hl
        C cc bc compat E ce se be' s ne
    refine ⟨R k,f,lo k,H,fun _ => rfl,levels,into,?_,ctrl k,?_⟩
    · intro l hl z hz
      obtain ⟨_,fit,ah,_⟩ := tests k _ (bf l).1 (f.E l) (f.ce l) (bf l).2 l hl z hz
      exact grid_cases no fit ah
    intro G cg bound
    apply (R k).adjusted_moves m hits spare (sc k) f G cg
    intro p i u
    have face := signs k p i _ (bc k i p)
    exact ⟨fun e => (face.1 e).trans_le (bound u i).1,
      fun e => (bound u i).2.trans_lt (face.2 e)⟩
  obtain ⟨hp,_,hm,_,hk,hk'⟩ := safe 0
  refine ⟨R,⟨⟨marked,fun _ => rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,
    m.tau_small,hσ,hρ,hp.1,hm,hk.1,hk'⟩,fun n i x r hr => (lt_min_iff.mp (be n i x r hr)).2,
    ?_,le_rfl,⟨ε,hε,fun n z => (sol n z.val z.property).2.2.2⟩⟩,charts,se,(fun _ => cross),fun _ => ⟨rfl,rfl,rfl⟩⟩
  exact fun n => miss n true

end
end Tame.Ray.Box
end

/-! ## StrongAnchorPatchDef -/
section

/-! A compact support for correcting the heights on a common section. -/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable {K : Knot}

structure AnchorPatch (D : ConeTest K) (P I V : Set Space) (V₀ U Z : Set FourPoints)
    (α : FourPoints → ℝ) : Prop where
  compact : IsCompact Z
  sub : Z ⊆ U
  cont : Continuous α
  unit : ∀ v, α v ∈ Icc (0:ℝ) 1
  zero : ∀ v ∉ Z, α v = 0
  inside : ∀ v ∈ V₀, (∀ j, v j ∈ V) → α v = 1
  clear : ∀ v ∈ Z, ∀ j, v j ∈ range K.curve → v j ∉ V → v j ∉ P
  covered : D.B ∩ sectionBox I ⊆ interior Z
  saturated : ∀ Q ∈ Support.planes K, ∀ C ⊆ InSection K Q, IsConnected C →
    (C ∩ (D.B ∩ Z)).Nonempty → Disjoint C (D.B \ Z)

end
end Tame.Ray.Box
end

/-! ## StrongAnchorPatch -/
section

/-!
# Saturated support for a correction on one common section

A marked base determines its listed plane uniquely. We first exclude
the compact sets of bases on the other planes. The enlarged interval
has no boundary point on the plane section. Membership in it is
therefore constant on each connected component of the section.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model Metric
noncomputable section
variable {K : Knot} {D : ConeTest K} {P I : Set Space}

theorem Marked.plane_neighborhood (h : Marked D) (hp : P ∈ Support.planes K) :
    ∃ N : Set FourPoints, IsOpen N ∧ InPlane P ⊆ N ∧
      ∀ v ∈ D.B ∩ N, v ∈ InSection K P := by
  obtain ⟨L,fin,sub,all⟩ := h.strongPlanes
  let C := ⋃ Q ∈ L \ {P}, D.B ∩ InPlane Q
  have cl : IsClosed C := by
    apply fin.diff.isClosed_biUnion
    intro Q hq
    apply D.bcompact.isClosed.inter
    rw [InPlane,ofPred_forall]
    exact isClosed_iInter fun i => (listed_closed (sub hq.1)).preimage (continuous_apply i)
  refine ⟨Cᶜ,cl.isOpen_compl,?_,?_⟩
  · intro v pv bad
    obtain ⟨Q,⟨hq,ne⟩,hv,qv⟩ := mem_iUnion₂.mp bad
    exact ne (h.unique_plane (sub hq) hp hv qv pv)
  rintro v ⟨hv,out⟩
  obtain ⟨Q,hq,qv⟩ := covered_iff.mp (h.covered hv)
  have eq : Q = P := by_contra fun ne =>
    out (mem_iUnion₂.mpr ⟨Q,⟨all Q hq v hv qv,ne⟩,hv,qv⟩)
  subst Q
  obtain ⟨x,_,rfl⟩ := hv
  exact fun i => ⟨vertices_mem _ _ _ _,qv i⟩

private theorem cuts_constant {V : Set Space} (op : IsOpen V)
    (bd : ∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y ∉ P)
    {C : Set FourPoints} (sub : C ⊆ InSection K P) (conn : IsConnected C)
    {v : FourPoints} (hc : v ∈ C) (mem : ∀ j, v j ∈ V) :
    ∀ w ∈ C, ∀ j, w j ∈ V := by
  intro w hw j
  let Y := (fun v : FourPoints => v j) '' C
  have pc : IsPreconnected Y := conn.2.image _ (continuous_apply j).continuousOn
  by_contra bad
  have cover : Y ⊆ closure V ∪ Vᶜ := fun y _ =>
    (em (y ∈ V)).imp_left fun hy => subset_closure hy
  obtain ⟨y,⟨x,hx,rfl⟩,cl,out⟩ := isPreconnected_closed_iff.mp pc _ _ isClosed_closure
    op.isClosed_compl cover ⟨v j,mem_image_of_mem _ hc,subset_closure (mem j)⟩
      ⟨w j,mem_image_of_mem _ hw,bad⟩
  exact bd _ cl (sub hx j).1 out (sub hx j).2

theorem Marked.patch (h : Marked D) (hp : P ∈ Support.planes K) (hi : SectionInterval K P I)
    {U O F : Set FourPoints} (op : IsOpen U) (inc : sectionBox I ⊆ U)
    (oo : IsOpen O) (cf : IsCompact F) (fo : F ⊆ O) (base : D.B ∩ sectionBox I ⊆ interior F) :
    ∃ S : Set Space, IsOpen S ∧ I ⊆ S ∧ ∀ V : Set Space, IsOpen V → I ⊆ V → closure V ⊆ S →
      (∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y ∉ P) →
        ∃ Z α, AnchorPatch D P I V (interior F) (U ∩ O) Z α := by
  obtain ⟨N,oN,pn,plane⟩ := h.plane_neighborhood hp
  have w := (op.inter oN).inter (isOpen_interior (s := F) |>.union D.bcompact.isClosed.isOpen_compl)
  obtain ⟨δ,pos,near⟩ := (sectionBox_compact hi (listed_closed hp)).exists_thickening_subset_open
    w fun v hv => ⟨⟨inc hv,pn (fun j => hi.on_plane (hv j))⟩,
      or_iff_not_imp_right.mpr fun h => base ⟨not_not.mp h,hv⟩⟩
  refine ⟨thickening δ I,isOpen_thickening,self_subset_thickening pos I,?_⟩
  intro V ov iv vs bd
  have close (v : FourPoints) (m : ∀ j, v j ∈ closure V) : v ∈ (U ∩ N) ∩ (interior F ∪ D.Bᶜ) := by
    choose y hy sm using fun j => mem_thickening_iff.mp (vs (m j))
    exact near (mem_thickening_iff.mpr ⟨y,hy,(dist_pi_lt_iff pos).mpr sm⟩)
  let T := F ∩ sectionBox (closure V)
  have ct : IsCompact T := by
    apply cf.inter_right
    rw [sectionBox,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_closure.preimage (continuous_apply i)
  let B := (range K.curve ∩ P) \ V
  have closed : IsClosed B := ((knot_compact K).isClosed.inter (listed_closed hp)).sdiff ov
  let R := (⋃ j : Fin 4, (fun v : FourPoints => v j) ⁻¹' B)ᶜ
  have oR : IsOpen R :=
    (isClosed_iUnion_of_finite fun j => closed.preimage (continuous_apply j)).isOpen_compl
  have sub : T ⊆ ((U ∩ N) ∩ O) ∩ R := by
    intro v hv
    refine ⟨⟨(close v hv.2).1,fo hv.1⟩,?_⟩
    intro bad
    obtain ⟨j,⟨hy,hp'⟩,out⟩ := mem_iUnion.mp bad
    exact bd _ (hv.2 j) hy out hp'
  obtain ⟨Z,cZ,tZ,zsub⟩ := exists_compact_between ct (((op.inter oN).inter oo).inter oR) sub
  obtain ⟨α,zα,oα,unit⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := Z)).isClosed_compl ct.isClosed
    (disjoint_left.mpr fun _ out ht => out (tZ ht))
  have inside (v : FourPoints) (m : v ∈ D.B) (mem : ∀ j, v j ∈ V) : v ∈ interior Z := by
    have keep : ∀ j, v j ∈ closure V := fun j => subset_closure (mem j)
    exact tZ ⟨interior_subset ((close v keep).2.resolve_right (fun h => h m)),keep⟩
  have clear (v) (hz : v ∈ Z) (j) (rng : v j ∈ range K.curve) (out : v j ∉ V) (pl : v j ∈ P) :
      False := (zsub hz).2 (mem_iUnion.mpr ⟨j,⟨rng,pl⟩,out⟩)
  have on {v} (hv : v ∈ D.B ∩ Z) : v ∈ InSection K P :=
    plane v ⟨hv.1,(zsub hv.2).1.1.2⟩
  have good {v} (hv : v ∈ D.B ∩ Z) (j) : v j ∈ V :=
    by_contra fun out => clear v hv.2 j (on hv j).1 out (on hv j).2
  refine ⟨Z,α,cZ,fun _ hz => ⟨(zsub hz).1.1.1,(zsub hz).1.2⟩,α.continuous,unit,
    fun _ out => zα (fun hi => out (interior_subset hi)),?_,clear,?_,?_⟩
  · exact fun _ hv m => oα ⟨interior_subset hv,fun j => subset_closure (m j)⟩
  · exact fun v hv => inside v hv.1 (fun j => iv (hv.2 j))
  rintro Q hQ C sub conn ⟨v,hc,hv⟩
  have eq := h.unique_plane hQ hp hv.1 (fun j => (sub hc j).2) (fun j => (on hv j).2)
  subst Q
  exact disjoint_left.mpr fun w hw h' => h'.2 <|
    interior_subset (inside w h'.1 (cuts_constant ov bd sub conn hc (good hv) w hw))

end
end Tame.Ray.Box
end

/-! ## StrongReachDef -/
section

/-! A probe consists of a fixed continuous displacement field.
Its target is the set of original solutions approached by positive
multiples of that field. The scale need not be specified in advance. -/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev Probe := {F : Field // ∀ i, Continuous (F i)}

def blank : Probe := ⟨0,fun _ => continuous_const⟩

def reached (p : Probe) : Set D.S :=
  Subtype.val ⁻¹' closure {z | ∃ a : ℝ, 0 < a ∧ z ∈ D.shifted p.val a}

theorem reached_closed (p : Probe) : IsClosed (D.reached p) :=
  isClosed_closure.preimage continuous_subtype_val

def survives (b : D.B) : Prop :=
  ∀ p : Probe, ∃ z : D.S, D.base z ∈ connectedComponent b ∧ z ∈ D.reached p

/-- Work with the physical tests until the plane has been fixed. -/
def winners : Set FourPoints := Subtype.val '' {b : D.B | D.survives b}

theorem winners_closed : IsClosed D.winners := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  suffices IsClosed {b : D.B | D.survives b} from
    (this.isCompact.image continuous_subtype_val).isClosed
  unfold survives
  rw [ofPred_forall]
  apply isClosed_iInter
  intro p
  have closed := ((D.reached_closed p).isCompact.image
    (ConnectedComponents.continuous_coe.comp D.base_cont)).isClosed
  convert closed.preimage ConnectedComponents.continuous_coe using 1
  ext x
  simp only [mem_preimage,mem_image,Function.comp_apply,ConnectedComponents.coe_eq_coe',
    mem_setOf_eq,and_comm]

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongReachOrd -/
section

/-! Apply the cone limit to a fixed field on the surviving component. -/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

/-- Choose the equation after the surviving component. Extend the scalar
station functions directly from this component before applying the normal. -/
theorem survives_universal (reg : D.Regular) {b : D.B} (h : D.survives b)
    {P : Set Space} (A : PlaneEquation P)
    (all : ∀ z : D.S, D.base z ∈ connectedComponent b →
      (∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P) ∧
        SparseSix K (timesOf D.hw D.hs z.val) P) :
    D.Universal b P A := by
  refine ⟨all,?_⟩
  intro g cg
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  letI : CompactSpace (connectedComponent b) :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let X := ↥(connectedComponent b) × Station K
  let incl : X → FourPoints × ℝ := fun z => (z.1.val.val,z.2.val)
  have ci : Continuous incl :=
    continuous_fst.subtype_val.subtype_val.prodMk continuous_snd.subtype_val
  have emb := ci.isClosedEmbedding (fun _ _ e =>
    Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst e))) (Subtype.ext (congrArg Prod.snd e)))
  choose u eq using fun i => (⟨g i,cg i⟩ : C(X,ℝ)).exists_extension' emb
  let F : Field := fun i q => (D.scale i q.1 q.2 * u i q) • A.n
  have cf (i) : Continuous (F i) :=
    ((D.scale_cont i).mul (u i).continuous).smul continuous_const
  obtain ⟨x,hx,near⟩ := h ⟨F,cf⟩
  change x.val ∈ closure {z | ∃ a : ℝ, 0 < a ∧ z ∈ D.shifted F a} at near
  obtain ⟨z,hz,tz⟩ := mem_closure_iff_seq_limit.mp near
  choose a pos hit using hz
  obtain ⟨on,sp⟩ := all x hx
  have cone := D.cone_of_shifted F cf A (reg.real _ x.property)
    (reg.interior _ x.property) on sp pos tz hit
  have key (i : Bool) :
      A.H (F i ((D.base x).val,D.value i x.val)) / D.distAt i x.val =
        g i (⟨D.base x,hx⟩,D.stationOf i x) := by
    rw [← show u i ((D.base x).val,D.value i x.val) =
      g i (⟨D.base x,hx⟩,D.stationOf i x) from congrFun (eq i) (⟨D.base x,hx⟩,D.stationOf i x)]
    simp only [F,map_smul,smul_eq_mul,A.normalized,mul_one]
    exact mul_div_cancel_left₀ _ (D.distAt_ne i x.property)
  refine ⟨x,hx,?_⟩
  rw [← key,← key]
  exact cone

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongAnchorCover -/
section

/-! Pin a recurring pair of section intervals on a single component. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

/-- Pin the two section intervals of a given connected simultaneous witness. -/
theorem Series.pin_witness (series : Series T R) (tiny : ArbitrarilySmall T)
    {P : Set Space} (hp : P ∈ Support.planes K)
    {a : FourPoints} (ha : a ∈ InSection K P)
    (hit : ∀ n, (connectedComponentIn (InSection K P) a ∩ (R n).winners).Nonempty) :
    ∃ I J b, PinnedCone T R P I J b ∧ a 0 ∈ I ∧ a 1 ∈ I ∧ a 2 ∈ J ∧ a 3 ∈ J := by
  let V := connectedComponentIn (InSection K P) a
  have sub : V ⊆ InSection K P := connectedComponentIn_subset _ _
  have hv : IsConnected V := isConnected_connectedComponentIn_iff.mpr ha
  have base (n) : ∃ b : (R n).B, b.val ∈ V ∧ (R n).survives b := by
    obtain ⟨_,hb,b,works,rfl⟩ := hit n
    exact ⟨b,hb,works⟩
  choose b inside works using base
  have contain (n) : ∀ v ∈ connectedComponent (b n), v.val ∈ V := by
    let C := Subtype.val '' connectedComponent (b n)
    have pc : IsPreconnected C :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    obtain ⟨N,op,inc,plane⟩ := (series.marked n).plane_neighborhood hp
    have cl : IsClopen ((Subtype.val : (R n).B → _) ⁻¹' InSection K P) := by
      refine ⟨(section_compact hp).isClosed.preimage continuous_subtype_val,?_⟩
      have e : (Subtype.val : (R n).B → _) ⁻¹' InSection K P = Subtype.val ⁻¹' N :=
        Set.ext fun v => ⟨fun h => inc (fun i => (h i).2),fun h => plane v.val ⟨v.property,h⟩⟩
      rw [e]
      exact op.preimage continuous_subtype_val
    have on : C ⊆ InSection K P := by
      rintro _ ⟨x,hx,rfl⟩
      exact cl.connectedComponent_subset (sub (inside n)) hx
    have start : (b n).val ∈ C := mem_image_of_mem _ mem_connectedComponent
    intro v hv'
    unfold V
    rw [connectedComponentIn_eq (inside n)]
    exact pc.subset_connectedComponentIn start on (mem_image_of_mem _ hv')
  obtain ⟨I,J,hi,hj,ends⟩ :=
    series.sections tiny hp sub hv
      (fun n => ⟨(b n).val,inside n,(b n).property⟩)
  refine ⟨I,J,b,⟨hp,hi,hj,?_,fun n v h => ends _ (contain n v h)⟩,ends _ (mem_connectedComponentIn ha)⟩
  intro n eq
  apply (R n).survives_universal (series.marked n).reg (works n) eq
  exact fun z hz => (series.marked n).all_on hp z (fun i => (sub (contain n _ hz) i).2)

end
end Tame.Ray.Box
end

/-! ## StrongCombine -/
section

/-!
# Combining finitely many local obstructions

Disjoint compact sets admit pairwise disjoint open neighborhoods.
Construct the individual fields inside these neighborhoods and sum
them. At any frame in the union only the corresponding summand can
contribute, so the bound and both station equations are unchanged.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
open scoped Function
noncomputable section
variable {K : Knot} (D : ConeTest K) {ι : Type*} [Finite ι]

theorem Removed.disjoint_union (Z : ι → Set FourPoints)
    (rem : ∀ i, D.Removed (Z i)) (dis : Pairwise (Disjoint on Z)) :
    D.Removed (⋃ i, Z i) := by
  classical
  letI := Fintype.ofFinite ι
  refine ⟨isCompact_iUnion (fun i => (rem i).compact),?_,?_⟩
  · rintro Q hQ C sub conn ⟨x,hx,hb,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    apply disjoint_left.mpr
    rintro y hy ⟨hyb,hyout⟩
    exact disjoint_left.mp ((rem i).saturated Q hQ C sub conn ⟨x,hx,hb,hi⟩) hy
      ⟨hyb, fun m => hyout (subset_iUnion Z i m)⟩
  choose F cf bound off avoids using fun i => (rem i).remove
  let G : Field := fun b y => ∑ i, F i b y
  have same (i : ι) (b : Bool) (v : FourPoints) (mem : v ∈ Z i) (s : ℝ) :
      G b (v,s) = F i b (v,s) :=
    Fintype.sum_eq_single i (fun j ne => off j b v (disjoint_left.mp (dis ne.symm) mem) s)
  have zero (b : Bool) (v : FourPoints) (out : v ∉ ⋃ i, Z i) (s : ℝ) : G b (v,s) = 0 :=
    Finset.sum_eq_zero fun i _ => off i b v (fun mem => out (subset_iUnion Z i mem)) s
  refine ⟨G,fun b => continuous_finsetSum _ fun i _ => cf i b,?_,zero,?_⟩
  · intro b v s hs
    by_cases mem : v ∈ ⋃ i, Z i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp mem
      rw [same i b v hi]
      exact bound i b v s hs
    rw [zero _ _ mem,norm_zero]
    exact (half_pos D.he).le
  intro z hit mem
  obtain ⟨i,hi⟩ := mem_iUnion.mp mem
  apply avoids i z _ hi
  exact replaceField hit (fun b t => congrArg ((1:ℝ) • ·) (same i b _ hi t))

theorem Removed.combine (C : ι → Set FourPoints) (cc : ∀ i, IsCompact (C i))
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (loc : ∀ i, ∀ U : Set FourPoints, IsOpen U → C i ⊆ U →
      ∃ Z, D.Removed Z ∧ C i ⊆ interior Z ∧ Z ⊆ U) :
    ∃ Z, D.Removed Z ∧ ∀ i, C i ⊆ interior Z := by
  obtain ⟨U,good,sep⟩ := Continuation.separate_closed (fun i => (cc i).isClosed) dis
  choose Z rem inside sub using fun i => loc i (U i) (good i).1 (good i).2
  have separated : Pairwise (Disjoint on Z) := fun i j h => (sep h).mono (sub i) (sub j)
  exact ⟨_,Removed.disjoint_union D Z rem separated,
    fun i => (inside i).trans (interior_mono (subset_iUnion Z i))⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongBarrierCore -/
section

/-!
# Adding a fixed field on a single slice

A cutoff on time and the four physical vertices is supported where
the last scalar equation fixes the selected time. A solution there
would be a solution of the excluded test. Consequently the added
term vanishes at every solution, even before passing to a limit.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {D : ConeTest K} {t : Time} {Z : Set FourPoints}

theorem Removed.cutoff (bar : D.Removed Z)
    (Q : StageFrame → ℝ) (G : FrameField)
    (lock : ∀ v ∈ Z, ∀ᶠ y in 𝓝 ((t,v) : StageFrame), Q y = y.1.val - t.val ∧
        ∀ i r, G i (y,r) = 0) :
    ∃ g : C(StageFrame,ℝ), (∀ p, g p ∈ Icc (0:ℝ) 1) ∧ (∀ v ∈ Z, g (t,v) = 1) ∧
      ∀ u x, g (u,x) ≠ 0 → Q (u,x) = 0 →
        u = t ∧ ∀ i r, G i ((u,x),r) = 0 := by
  let S := {y : StageFrame | Q y = y.1.val - t.val ∧
        ∀ i r, G i (y,r) = 0}
  have incl : ({t} ×ˢ Z : Set StageFrame) ⊆ interior S := by
    rintro ⟨u,v⟩ ⟨(rfl : u = t),hv⟩
    exact mem_interior_iff_mem_nhds.mpr (lock v hv)
  obtain ⟨g,off,on,bd⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := S)).isClosed_compl (isClosed_singleton.prod bar.compact.isClosed)
    (disjoint_left.mpr fun _ h k => h (incl k))
  refine ⟨g,bd,fun v hv => on ⟨rfl,hv⟩,?_⟩
  intro u x ne eq
  have h : (u,x) ∈ S :=
    interior_subset (by_contra fun bad => ne (off bad))
  exact ⟨Subtype.ext (sub_eq_zero.mp (h.1.symm.trans eq)),h.2⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## ShapeAdjustedLimit -/
section

/-! Positive displacements may be arbitrarily small. Compactness of the
record window gives a zero-scale solution approached by these solutions. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Filter Split
noncomputable section
variable {K : Knot} {D : ConeTest K} {f : Schedule D.τ} {L : Time → PairLevel}

theorem AdjustedMoves.contact_limit (resp : D.AdjustedMoves f L) (cl : Continuous L)
    (H : ℝ → FrameField)
    (ch : ∀ i, Continuous (fun x : ℝ × StageFrame × ℝ => H x.1 i x.2))
    (size : ∀ i y, ∀ r ∈ Icc 0 (lastStation K), ‖H 0 i (y,r)‖ < D.η)
    (Q : StageFrame → ℝ) (cq : Continuous Q)
    (neg : ∀ v, Q (0,v) < 0) (pos : ∀ v, 0 < Q (1,v)) :
    ∃ (u : Time) (z : TestPoint D.τ),
      (z ∈ (D.vary f (L u)).shifted (observed (H 0) u) 1 ∧ Q (u,vertices K D.w z.1) = 0) ∧
      ∃ᶠ p : ℝ × Time × TestPoint D.τ in 𝓝 (0,u,z), 0 < p.1 ∧
        p.2.2 ∈ (D.vary f (L p.2.1)).shifted (observed (H p.1) p.2.1) 1 ∧
        Q (p.2.1,vertices K D.w p.2.2.1) = 0 := by
  let X := Time × FrameBase D.τ
  let π : X × ℝ → StageFrame × ℝ := fun p => ((p.1.1,vertices K D.w p.1.2),p.2)
  have cp : Continuous π := (continuous_fst.fst.prodMk
    ((vertices_continuous K D.w).comp continuous_fst.snd)).prodMk continuous_snd
  have small : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, ∀ x ∈ (univ : Set X) ×ˢ Icc (0:ℝ) (lastStation K),
      ‖H e i (π x)‖ ≤ D.η := by
    rw [eventually_all]
    intro i
    apply (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro x hx
    have c := (ch i).comp (continuous_fst.prodMk (cp.comp continuous_snd))
    exact ((c.norm.tendsto (0,x)).eventually_lt_const (size i _ _ hx.2)).mono fun _ h => h.le
  let P := {p : ℝ × Time × TestPoint D.τ |
    p.2.2 ∈ (D.vary f (L p.2.1)).shifted (observed (H p.1) p.2.1) 1 ∧
    Q (p.2.1,vertices K D.w p.2.2.1) = 0}
  have closed : IsClosed P := (D.adjusted_closed f cl H ch).inter
    (isClosed_eq (cq.comp (continuous_snd.fst.prodMk
      ((vertices_continuous K D.w).comp continuous_snd.snd.fst))) continuous_const)
  suffices ∃ y ∈ D.adjustedWindow, ∃ᶠ p in 𝓝 ((0:ℝ),y), 0 < p.1 ∧ p ∈ P by
    obtain ⟨⟨u,z⟩,_,hit⟩ := this
    exact ⟨u,z,(hit.mono fun _ h => h.2).mem_of_closed closed,hit⟩
  by_contra! bad
  have off : ∀ᶠ a in 𝓝 (0:ℝ), ∀ y ∈ D.adjustedWindow, ¬ (0 < a ∧ (a,y) ∈ P) := by
    apply D.compact_adjustedWindow.eventually_forall_of_forall_eventually
    intro y hy
    exact (bad y hy).mono fun _ h k => h k.1 k.2
  obtain ⟨a,ha,ok,out⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (small.and off)).exists
  obtain ⟨u,z,hz,q⟩ := resp (H a) (fun i => (ch i).comp (continuous_const.prodMk continuous_id))
    (fun i t x r hr => ok i ((t,x),r) ⟨mem_univ _,hr⟩) Q cq neg pos
  exact out (u,z) ⟨mem_univ _,(D.vary f (L u)).hit_window hz⟩ ⟨ha,hz,q⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongBarrierPick -/
section

/-!
# A marked slice with no vanishing displacement on its protected set

The cutoffs are fixed before choosing displacement amplitudes. On
a neighborhood of each original record, exactly one field is used.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section

variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ)

set_option maxHeartbeats 1000000 in
theorem barrier_pick {L : Time → PairLevel} {t₀ : Time} {Z : Set FourPoints}
    (resp : D.AdjustedMoves f L) {R : ConeTest K} (bar : R.Removed Z)
    (mark : Chart (D.vary f (L t₀)) R) (budget : D.η = R.η) {ι : Type*}
    (tag : ↥(D.sweep f L ∪ ({t₀} ×ˢ Z : Set StageFrame)) → ι) (lc : IsLocallyConstant tag) (cl : Continuous L)
    (t : ι → Time) (ht : ∀ i, (t i).val ∈ Ioo (0:ℝ) 1)
    (F : ι → Probe)
    (a₀ : ι) (fixed : ∀ x, x.val ∈ ({t₀} ×ˢ Z : Set StageFrame) → tag x = a₀)
    (time : t a₀ = t₀) (empty : F a₀ = blank) :
    ∃ (a : ι) (x : (D.vary f (L (t a))).S),
      tag ⟨(t a,vertices K D.w x.val.1), Or.inl ((D.vary f (L (t a))).base x).property⟩ = a ∧
      (t a,vertices K D.w x.val.1) ∉ ({t₀} ×ˢ Z : Set StageFrame) ∧
      x ∈ (D.vary f (L (t a))).reached (F a) := by
  classical
  let X := D.sweep f L ∪ ({t₀} ×ˢ Z : Set StageFrame)
  have compact : IsCompact X := (D.sweep_compact f cl).union (isCompact_singleton.prod bar.compact)
  obtain ⟨s,g,mem,c,p,u,n⟩ := tag_weights compact tag lc a₀
  let T (y : StageFrame) := ∑ a ∈ s, g a y • (t a).val
  have mid (y) : T y ∈ Ioo (0:ℝ) 1 :=
    (convex_Ioo (𝕜 := ℝ) 0 1).sum_mem (fun a _ => p y a) (u y) (fun a _ => ht a)
  let Q (y : StageFrame) := y.1.val - T y
  have cQ : Continuous Q := continuous_fst.subtype_val.sub
    (continuous_finsetSum _ fun a _ => (c a).smul continuous_const)
  have neg (v) : Q (0,v) < 0 := sub_neg.mpr (mid _).1
  have pos (v) : 0 < Q (1,v) := sub_pos.mpr (mid _).2
  let G : FrameField := fun i y => ∑ a ∈ s, g a y.1 • (F a).val i (y.1.2,y.2)
  have cG (i) : Continuous (G i) := continuous_finsetSum _ fun a _ =>
    ((c a).comp continuous_fst).smul
      (((F a).property i).comp (continuous_fst.snd.prodMk continuous_snd))
  have agree (q : X) : ∀ᶠ y in 𝓝 q.val, Q y = y.1.val - (t (tag q)).val ∧
      ∀ i r, G i (y,r) = (F (tag q)).val i (y.2,r) := by
    filter_upwards [n q] with y h
    simp [G,Q,T,h,ite_smul,mem]
  have lock : ∀ v ∈ Z, ∀ᶠ y in 𝓝 ((t₀,v) : StageFrame), Q y = y.1.val - t₀.val ∧
      ∀ i r, G i (y,r) = 0 := by
    intro v hv
    let q : X := ⟨(t₀,v),Or.inr ⟨rfl,hv⟩⟩
    have eq := fixed q ⟨rfl,hv⟩
    filter_upwards [agree q] with y hy
    rw [eq,time,empty] at hy
    exact hy
  -- Use the actual removing field of the marked box. At a contact
  -- where the cutoff is active the time equation forces the marked time.
  obtain ⟨w,bd,on,frozen⟩ := bar.cutoff Q G lock
  obtain ⟨J,cJ,nb,off,miss⟩ := bar.remove
  let H (a : ℝ) : FrameField := fun i y =>
    a • G i y + w y.1 • J i (y.1.2,y.2)
  have ch (i) : Continuous (fun x : ℝ × StageFrame × ℝ => H x.1 i x.2) :=
    (continuous_fst.smul ((cG i).comp continuous_snd)).add
      ((w.continuous.comp continuous_snd.fst).smul
        ((cJ i).comp (continuous_snd.fst.snd.prodMk continuous_snd.snd)))
  have size (i y r) (hr : r ∈ Icc 0 (lastStation K)) : ‖H 0 i (y,r)‖ < D.η := by
    rw [budget]
    simp only [H,zero_smul,zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (bd y).1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (bd y).2).trans (nb _ _ _ hr)).trans_lt
      (half_lt_self R.he)
  have remove (a u) (z : TestPoint D.τ)
      (hit : z ∈ (D.vary f (L u)).shifted (observed (H a) u) 1)
      (eq : Q (u,vertices K D.w z.1) = 0) :
      (u,vertices K D.w z.1) ∉ ({t₀} ×ˢ Z : Set StageFrame) ∧
        ∀ i r, H a i ((u,vertices K D.w z.1),r) = a • G i ((u,vertices K D.w z.1),r) := by
    let v := vertices K D.w z.1
    have avoid : (u,v) ∉ ({t₀} ×ˢ Z : Set StageFrame) := by
      rintro ⟨(rfl : u = t₀),hv⟩
      have zero := (frozen _ v ((on _ hv).trans_ne one_ne_zero) eq).2
      have h : z ∈ (D.vary f (L u)).shifted J 1 := by
        apply replaceField hit
        intro i r
        change (1:ℝ) • (a • G i ((u,v),r) + w (u,v) • J i (v,r)) = (1:ℝ) • J i (v,r)
        rw [zero,on _ hv,smul_zero,zero_add,one_smul]
      obtain ⟨shift,same⟩ := mark.moved h
      exact miss _ shift (same.symm ▸ hv)
    refine ⟨avoid,fun i r => add_eq_left.mpr ?_⟩
    change w (u,v) • J i (v,r) = 0
    by_cases zero : w (u,v) = 0
    · rw [zero,zero_smul]
    rw [off i _ (fun hv => avoid ⟨(frozen _ _ zero eq).1,hv⟩),smul_zero]
  obtain ⟨b,z,⟨hit,zero⟩,near⟩ := resp.contact_limit cl H ch size Q cQ neg pos
  obtain ⟨out,pure⟩ := remove 0 b z hit zero
  have orig : z ∈ (D.vary f (L b)).S := by
    rw [← shifted_zero _ (observed G b)]
    exact replaceField hit fun i r => (one_smul _ _).trans (pure i r)
  let q : X := ⟨(b,vertices K D.w z.1),Or.inl ((D.vary f (L b)).base ⟨z,orig⟩).property⟩
  have hb : b = t (tag q) := Subtype.ext
    (sub_eq_zero.mp ((agree q).self_of_nhds.1.symm.trans zero))
  have cp : Continuous (fun p : ℝ × Time × TestPoint D.τ => (p.2.1,vertices K D.w p.2.2.1)) :=
    continuous_snd.fst.prodMk ((vertices_continuous K D.w).comp continuous_snd.snd.fst)
  have locked := near.and_eventually ((cp.tendsto (0,b,z)).eventually (agree q))
  have reach : z ∈ closure {x | ∃ a : ℝ, 0 < a ∧
      x ∈ (D.vary f (L (t (tag q)))).shifted (F (tag q)).val a} := by
    apply mem_closure_iff_frequently.mpr
    apply (continuous_snd.snd.tendsto ((0:ℝ),b,z)).frequently
    apply locked.mono
    rintro ⟨a,u,y⟩ ⟨⟨pos,hit,zero⟩,eq,fields⟩
    have e : u = t (tag q) := Subtype.ext (sub_eq_zero.mp (eq.symm.trans zero))
    refine ⟨a,pos,?_⟩
    rw [← e]
    exact replaceField hit fun i r => (one_smul _ _).trans
      (((remove a u y hit zero).2 i r).trans (congrArg (a • ·) (fields i r)))
  generalize ha : tag q = label at hb reach
  subst b
  exact ⟨label,⟨z,orig⟩,ha,out,reach⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongReachGlue -/
section

/-! A locally constant choice of fields is realized by a single field
which agrees with the assigned one near each physical frame. -/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section

variable {K : Knot} (D : ConeTest K)

theorem combine_probes (tag : D.B → Probe) (lc : IsLocallyConstant tag) :
    ∃ p : Probe, ∀ z ∈ D.reached p, z ∈ D.reached (tag (D.base z)) := by
  classical
  obtain ⟨s,g,mem,c,_,_,n⟩ := tag_weights D.bcompact tag lc blank
  let F : Field := fun i y => ∑ a ∈ s, g a y.1 • a.val i y
  refine ⟨⟨F,fun i => continuous_finsetSum _ fun a _ =>
    ((c a).comp continuous_fst).smul (a.property i)⟩,?_⟩
  intro z hz
  have near := (((vertices_continuous K D.w).comp continuous_fst).continuousAt
    (x := z.val)).eventually (n (D.base z))
  change z.val ∈ closure {x | ∃ a : ℝ, 0 < a ∧ x ∈ D.shifted F a} at hz
  apply mem_closure_iff_frequently.mpr
  apply ((mem_closure_iff_frequently.mp hz).and_eventually near).mono
  rintro x ⟨⟨a,ha,hx⟩,eq⟩
  refine ⟨a,ha,replaceField hx ?_⟩
  intro i r
  change ∀ a, g a (vertices K D.w x.1) = if a = tag (D.base z) then 1 else 0 at eq
  simp [F,eq,ite_smul,mem]

theorem survives_in (U : Set D.B) (hu : IsClosed U)
    (force : ∀ p : Probe, ∃ z ∈ D.reached p, D.base z ∈ U) :
    ∃ b ∈ U, D.survives b := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  let T (p : Probe) := D.base '' D.reached p ∩ U
  have closed (p) : IsClosed (T p) :=
    ((D.reached_closed p).isCompact.image D.base_cont).isClosed.inter hu
  have must : Continuation.Unavoidable T := by
    intro tag lc
    obtain ⟨p,hp⟩ := D.combine_probes tag lc
    obtain ⟨z,hz,hU⟩ := force p
    exact ⟨D.base z,mem_image_of_mem _ (hp z hz),hU⟩
  obtain ⟨b,hb⟩ := must.component closed
  obtain ⟨x,hx,_,hU⟩ := hb blank
  refine ⟨x,hU,?_⟩
  intro p
  obtain ⟨_,hw,⟨w,target,rfl⟩,_⟩ := hb p
  exact ⟨w,connectedComponent_eq hx ▸ hw,target⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongBarrierJoint -/
section

/-!
# A common component meeting the ordinary targets and the allowed slice

Each level has all its continuous physical tests. One additional label
selects the marked slice, where the solution has to avoid the barrier.
Enlarge each ordinary target by the barrier. Any component meeting
the allowed slice stays in the old sweep by boundary bumping.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ)

private theorem chart_probe {R : ConeTest K} (chart : Chart D R) (p : Probe)
    (x : D.S) (hx : x ∈ D.reached p) :
    ∃ y ∈ R.reached p, (R.base y).val = (D.base x).val := by
  obtain ⟨hy,eq⟩ := chart.original x.property
  refine ⟨⟨chart.f x.val,hy⟩,?_,eq⟩
  change x.val ∈ closure {z | ∃ a : ℝ, 0 < a ∧ z ∈ D.shifted p.val a} at hx
  apply closure_minimal _ (isClosed_closure.preimage chart.cf) hx
  rintro z ⟨a,pa,hz⟩
  exact subset_closure ⟨a,pa,(chart.moved hz).1⟩

set_option maxHeartbeats 1000000 in
theorem barrier_targets {G : Time → PairLevel} (cg : Continuous G)
    (resp : D.AdjustedMoves f G)
    {ι : Type} (R : ι → ConeTest K)
    (t : ι → Time) (ht : ∀ n, (t n).val ∈ Ioo (0:ℝ) 1)
    (chart : ∀ n, Nonempty (Chart (D.vary f (G (t n))) (R n)))
    (m : ι) {Z : Set FourPoints} (bar : (R m).Removed Z) (budget : D.η = (R m).η)
    (cov : (R m).B ⊆ Covered K)
    (cover : ∀ C ⊆ D.sweep f G, IsCompact C → IsConnected C →
      (∃ q ∈ C, q.2 ∈ Covered K) →
      ∃ P ∈ Support.planes K, Prod.snd '' C ⊆ InSection K P) :
    ∃ P ∈ Support.planes K, ∃ C ⊆ InSection K P, IsConnected C ∧
      (∀ n, (C ∩ (R n).winners).Nonempty) ∧ (C ∩ ((R m).B \ Z)).Nonempty := by
  classical
  let t₀ := t m
  let mark := Classical.choice (chart m)
  let W : Set StageFrame := {t₀} ×ˢ Z
  let X := D.sweep f G ∪ W
  have cw : IsCompact W := isCompact_singleton.prod bar.compact
  letI : CompactSpace X := isCompact_iff_compactSpace.mp ((D.sweep_compact f cg).union cw)
  let B : Set StageFrame := {t₀} ×ˢ ((R m).B \ Z)
  have cb : IsClosed B := isClosed_singleton.prod bar.closed
  let T : Option (ι × Probe) → Set X
    | none => Subtype.val ⁻¹' B
    | some a => (Subtype.val ⁻¹' W) ∪ {x : X |
      x.val.2 ∈ (fun y : (R a.1).S => ((R a.1).base y).val) '' (R a.1).reached a.2}
  have cl : ∀ a, IsClosed (T a) := by
    rintro (_|a)
    · exact cb.preimage continuous_subtype_val
    letI : CompactSpace (R a.1).S := isCompact_iff_compactSpace.mp (R a.1).compact
    apply (cw.isClosed.preimage continuous_subtype_val).union
    exact (((R a.1).reached_closed a.2).isCompact.image (R a.1).base_cont.subtype_val).isClosed.preimage
      continuous_subtype_val.snd
  let atTime : Option (ι × Probe) → Time
    | none => t₀
    | some a => t a.1
  have interior (a) : (atTime a).val ∈ Ioo (0:ℝ) 1 := by
    cases a with
    | none => exact ht m
    | some a => exact ht _
  let F : Option (ι × Probe) → Probe
    | none => blank
    | some a => a.2
  have force : Continuation.Unavoidable T := by
    intro tag lc
    by_contra! miss
    have fixed (x : X) (hx : x.val ∈ W) : tag x = none := by
      cases eq : tag x with
      | none => rfl
      | some a => exact (miss x (by rw [eq]; exact Or.inl hx)).elim
    obtain ⟨a,x,hg,out,hit⟩ := D.barrier_pick f resp bar mark budget tag lc cg atTime interior
      F none fixed rfl rfl
    let q : X := ⟨(atTime a,vertices K D.w x.val.1),Or.inl ((D.vary f (G (atTime a))).base x).property⟩
    apply miss q
    rw [show tag q = a from hg]
    cases a with
    | none => exact ⟨rfl,mark.base_subset ((D.vary f (G t₀)).base x).property,fun h => out ⟨rfl,h⟩⟩
    | some a =>
      exact Or.inr ((D.vary f (G (t a.1))).chart_probe (Classical.choice (chart a.1)) a.2 x hit)
  obtain ⟨x,all⟩ := force.component cl
  let V := (Subtype.val : X → StageFrame) '' connectedComponent x
  have cv : IsCompact V := isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have seen {q : X} (hq : q ∈ connectedComponent x) : q.val.2 ∈ Prod.snd '' V :=
    mem_image_of_mem _ (mem_image_of_mem _ hq)
  have conn : IsConnected V := isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  obtain ⟨q,hq,hit⟩ := all none
  have sub : V ⊆ X := by rintro _ ⟨p,_,rfl⟩; exact p.property
  have here : q.val ∈ V := mem_image_of_mem _ hq
  have hB : q.val.2 ∈ (R m).B \ Z := (show q.val ∈ B from hit).2
  -- Every subcontinuum of the original sweep through q is in a
  -- single plane. Saturation therefore keeps it out of the patch.
  have protect (C) (s : C ⊆ D.sweep f G) (c : IsCompact C) (k : IsConnected C)
      (inC : q.val ∈ C) :
      ∃ P ∈ Support.planes K, Prod.snd '' C ⊆ InSection K P ∧ Disjoint C W := by
    obtain ⟨P,hp,section'⟩ := cover C s c k ⟨q.val,inC,cov hB.1⟩
    refine ⟨P,hp,section',disjoint_left.mpr ?_⟩
    rintro y hy ⟨ht,hz⟩
    have mem : y.2 ∈ (D.vary f (G t₀)).B := by
      rw [← show y.1 = t₀ from ht]
      exact s hy
    have apart := bar.saturated P hp _ section' (k.image _ continuous_snd.continuousOn)
      ⟨y.2,mem_image_of_mem _ hy,mark.base_subset mem,hz⟩
    exact disjoint_left.mp apart (mem_image_of_mem _ inC) hB
  have inc : V ⊆ D.sweep f G := by
    by_contra bad
    obtain ⟨z,hz,out⟩ := not_subset.mp bad
    obtain ⟨A,part,ca,connected,h,y,hy,w⟩ :=
      Continuation.component_leaves_open cv conn (D.sweep_compact f cg).isClosed
        cw.isClosed.isOpen_compl (fun _ m => (sub m.1).resolve_right m.2)
        here (q.property.resolve_right fun h => hB.2 h.2) hz out
    obtain ⟨_,_,_,apart⟩ := protect A (part.trans inter_subset_right) ca connected h
    exact w (disjoint_left.mp apart hy)
  obtain ⟨P,p,section',off⟩ := protect V inc cv conn here
  refine ⟨P,p,Prod.snd '' V,section',conn.image _ continuous_snd.continuousOn,?_,
    ⟨q.val.2,seen hq,hB⟩⟩
  · intro n
    obtain ⟨b,bv,hb⟩ := (R n).survives_in (Subtype.val ⁻¹' (Prod.snd '' V))
      ((cv.image continuous_snd).isClosed.preimage continuous_subtype_val) (by
        intro p
        obtain ⟨q,hq,hq'⟩ := all (some ⟨n,p⟩)
        obtain ⟨z,hz,ez⟩ := hq'.resolve_left (disjoint_left.mp off (mem_image_of_mem _ hq))
        refine ⟨z,hz,?_⟩
        change ((R n).base z).val ∈ Prod.snd '' V
        exact (show ((R n).base z).val = q.val.2 from ez).symm ▸ seen hq)
    exact ⟨b.val,bv,b,hb,rfl⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongGridVisit -/
section

/-!
# Visiting all ordinary targets while avoiding a removed patch

A shifted chart preserves the physical frame even on the test used
to remove the patch. The grid continuation therefore meets the
complement on that slice. This supplies a covered frame in the same
continuum as all the ordinary winners.
-/
namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

theorem strong_grid_visit (series : Series T R)
    (s : Finset ℕ) {m : ℕ} (hm : m ∈ s)
    (adj : FixedCharts T R)
    {Z : Set FourPoints} (patch : (R m).Removed Z) :
    ∃ P ∈ Support.planes K, ∃ C ⊆ InSection K P, IsConnected C ∧
      (∀ n ∈ s, (C ∩ (R n).winners).Nonempty) ∧
      (C ∩ ((R m).B \ Z)).Nonempty := by
  let i : s := ⟨m,hm⟩
  obtain ⟨D,f,lo,H,budget,hT,charts,eqs,ctrl,response⟩ := adj s ⟨m,hm⟩
  obtain ⟨G,t,cg,lg,ht,levels,cover⟩ := strong_grid D f eqs i hT ctrl
  have chart (n : s) : Nonempty (ConeTest.Chart (D.vary f (G (t n))) (R n)) := by
    rw [levels]
    exact charts n
  obtain ⟨P,p,C,inc,conn,hits,out⟩ :=
    D.barrier_targets f cg (response G cg lg) (fun n : s => R n)
      t ht chart i patch (budget m) (series.marked m).covered cover
  refine ⟨P,p,C,inc,conn,?_,out⟩
  exact fun n hn => hits ⟨n,hn⟩

end
end Tame.Ray.Box
end

/-! ## StrongUnremoved -/
section

/-!
# Obstruction to removing the common intervals

Once the two colors are known to lie in one interval, index the local
corrections by those intervals alone. Choose one small test for all of
them. A connected component meeting every test then survives their
combined removal, a contradiction.
-/
namespace Tame.Ray.Box
open Set Topology Split Filter
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

theorem Series.obstruction (series : Series T R) (tiny : ArbitrarilySmall T)
    (adj : FixedCharts T R)
    (same : ∀ P I J b, PinnedCone T R P I J b → I = J)
    (remove : ∀ P I b, PinnedCone T R P I I b →
      ∃ a : ℝ, 0 < a ∧ ∀ m, (∀ j, T m j < a) →
        ∀ O : Set FourPoints, IsOpen O → (R m).B ∩ sectionBox I ⊆ O →
          ∃ Z, (R m).Removed Z ∧ (R m).B ∩ sectionBox I ⊆ interior Z ∧ Z ⊆ O) :
    False := by
  classical
  let s : Set (Set Space) := {I | ∃ P b, PinnedCone T R P I I b}
  have fin : s.Finite := by
    apply (series.marked 0).sections_finite.subset
    rintro I ⟨P,b,pin⟩
    obtain ⟨l,r,p,q⟩ := pin.ends 0 _ mem_connectedComponent
    exact ⟨P,pin.listed,pin.left,(b 0).val,(b 0).property,fun i => by
      fin_cases i <;> first | exact l | exact r | exact p | exact q⟩
  letI : Finite s := fin.to_subtype
  choose P b pin using fun i : s => i.property
  choose a ha loc using fun i : s => remove _ _ _ (pin i)
  have small : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, e < a i := eventually_all.mpr (fun i => gt_mem_nhds (ha i))
  obtain ⟨e,pos,le⟩ := (eventually_mem_nhdsWithin.and
    (small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  obtain ⟨m,low⟩ := tiny e pos
  let C (i : s) := (R m).B ∩ sectionBox i.val
  have cc (i) : IsCompact (C i) := (R m).bcompact.inter_right
    (sectionBox_compact (pin i).left (listed_closed (pin i).listed)).isClosed
  have dis : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro v ⟨hv,hi⟩ ⟨_,hj⟩
    have eq : P i = P j := (series.marked m).unique_plane (pin i).listed (pin j).listed hv
      (fun k => (pin i).left.on_plane (hi k)) (fun k => (pin j).left.on_plane (hj k))
    have right : SectionInterval K (P i) j.val := eq.symm ▸ (pin j).left
    exact (pin i).left.outside right (Subtype.val_injective.ne ne) (hi 0) (hj 0)
  obtain ⟨Z,cut,all⟩ := ConeTest.Removed.combine (R m) C cc dis
    (fun i => loc i m (fun j => (low j).trans (le i)))
  obtain ⟨L,fin,list,anchor⟩ := (series.marked m).strongPlanes
  letI : Finite L := fin.to_subtype
  have often : ∃ᶠ t : Finset ℕ in atTop, ∃ p : L, ∃ V ⊆ InSection K p.val,
      IsConnected V ∧ (V ∩ ((R m).B \ Z)).Nonempty ∧
        ∀ n ∈ t, (V ∩ (R n).winners).Nonempty := by
    refine Frequently.of_forall fun t => ?_
    obtain ⟨P,hp,V,sv,conn,visit,x,hx,hb,away⟩ :=
      strong_grid_visit series (insert m t) (Finset.mem_insert_self ..) adj cut
    exact ⟨⟨P,anchor P hp x hb (fun j => (sv hx j).2)⟩,V,sv,conn,⟨x,hx,hb,away⟩,
      fun n hn => visit n (Finset.mem_insert_of_mem hn)⟩
  obtain ⟨p,recur⟩ := frequently_exists.mp often
  let X := InSection K p.val
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (section_compact (list p.property))
  let Q (H : Set FourPoints) := ConnectedComponents.mk '' ((Subtype.val : ↥X → _) ⁻¹' H)
  have compact {H} (h : IsClosed H) : IsCompact (Q H) :=
    (h.preimage continuous_subtype_val).isCompact.image ConnectedComponents.continuous_coe
  have meet (t : Finset ℕ) :
      (Q ((R m).B \ Z) ∩ ⋂ n ∈ t, Q ((R n).winners)).Nonempty := by
    obtain ⟨_,⟨V,sv,conn,⟨x,hx,hb⟩,visit⟩,large⟩ :=
      (recur.and_eventually (eventually_ge_atTop t)).exists
    refine ⟨_,⟨⟨x,sv hx⟩,hb,rfl⟩,mem_iInter₂.mpr ?_⟩
    intro n hn
    obtain ⟨y,hy,w⟩ := visit n (large hn)
    have inc := conn.2.subset_connectedComponentIn hx sv hy
    rw [connectedComponentIn_eq_image (sv hx)] at inc
    obtain ⟨z,hz,rfl⟩ := inc
    exact ⟨z,w,ConnectedComponents.coe_eq_coe'.mpr hz⟩
  obtain ⟨_,⟨x,⟨hb,away⟩,rfl⟩,hits⟩ := (compact cut.closed).inter_iInter_nonempty
    (fun n => Q ((R n).winners))
    (fun n => (compact (R n).winners_closed).isClosed) meet
  obtain ⟨I,J,b,pin,l,r,u,v⟩ := series.pin_witness tiny (list p.property) x.property (by
    intro n
    obtain ⟨z,hz,e⟩ := mem_iInter.mp hits n
    rw [connectedComponentIn_eq_image x.property]
    exact ⟨z.val,mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.mp e),hz⟩)
  obtain rfl := same _ _ _ _ pin
  exact away (interior_subset (all ⟨I,p.val,b,pin⟩ ⟨hb,fun i => by
    fin_cases i <;> first | exact l | exact r | exact u | exact v⟩))

end
end Tame.Ray.Box
end

/-! ## ArrayEnds -/
section

/-!
# Uniform gaps and the two fixed sections at a row limit

Both section components are closed. Hence every cluster retains the
same two section memberships, as well as the three uniform time gaps.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem left_closed : IsClosed A.I := A.pin.left.isClosed (listed_closed A.pin.listed)
theorem right_closed : IsClosed A.J := A.pin.right.isClosed (listed_closed A.pin.listed)

namespace Cluster
variable {A} {m n : ℕ} {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b)

theorem right_end : K.curve (c.t 3) ∈ A.J := by
  apply A.right_closed.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 3))
  exact Eventually.of_forall fun k => (A.pin.ends _ _ (c.signed k).1).2.2.1

theorem right_tip : K.curve (c.t 4) ∈ A.J := by
  apply A.right_closed.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 4))
  exact Eventually.of_forall fun k => (A.pin.ends _ _ (c.signed k).1).2.2.2

end Cluster
end ScaleArray
end
end Tame.Ray.Box
end

/-! ## SweepThreshold -/
section

/-!
# A threshold selected simultaneously on all records

The closed set of failures of the prescribed open conditions has compact
image in physical space. Avoiding that image lets one use a *single*
positive marker and threshold for the entire compact family.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology
noncomputable section

variable {Z B X : Type*} [TopologicalSpace Z] [TopologicalSpace B]
  [TopologicalSpace X] [T2Space X] [T2Space B] [NormalSpace B]

/-- An open condition on records true over a point persists over a whole
short segment of the curve, uniformly in the record. -/
theorem short_segment {S G : Set Z} (compact : IsCompact S) (good : IsOpen G)
    {hit : Z → X} (ch : Continuous hit) {p : ℝ → X} (cp : Continuous p)
    {t : ℝ} (atP : ∀ z ∈ S, hit z = p t → z ∈ G) :
    ∀ᶠ r in 𝓝 t, ∀ z ∈ S, hit z ∈ p '' Icc t r → z ∈ G := by
  let C := hit '' (S ∩ Gᶜ)
  have cC : IsCompact C := (compact.inter_right good.isClosed_compl).image ch
  have away : p t ∉ C := by
    rintro ⟨z,⟨hz,bad⟩,eq⟩
    exact bad (atP z hz eq)
  have mem := (cC.isClosed.isOpen_compl.preimage cp).mem_nhds (x := t) away
  obtain ⟨a,b,ht,near,sub⟩ := exists_Icc_mem_subset_of_mem_nhds mem
  filter_upwards [near] with r hr
  rintro z hz ⟨u,hu,eq⟩
  exact by_contra fun bad =>
    sub (Icc_subset_Icc ht.1 hr.2 hu) ⟨z,⟨hz,bad⟩,eq.symm⟩

/-- Raise a continuous floor to at least a prescribed level outside
an open set, preserving the floor along a specified compact subset. -/
theorem raise_threshold {C U : Set B} (compact : IsCompact C)
    (oU : IsOpen U) (sub : C ⊆ U) {T₀ : B → ℝ} (cT : Continuous T₀) (high : ℝ) :
    ∃ T : B → ℝ, Continuous T ∧ (∀ b, T₀ b ≤ T b) ∧
      (∀ b, b ∉ U → high ≤ T b) ∧ EqOn T T₀ C := by
  obtain ⟨f,zero,one,bound⟩ := exists_continuous_zero_one_of_isClosed compact.isClosed
    oU.isClosed_compl (disjoint_left.mpr fun _ h h' => h' (sub h))
  refine ⟨fun b => T₀ b + f b * max 0 (high - T₀ b),
    cT.add (f.continuous.mul (continuous_const.max (continuous_const.sub cT))),?_,?_,?_⟩
  · exact fun b => le_add_of_nonneg_right (mul_nonneg (bound b).1 (le_max_left _ _))
  · intro b hb
    have e : f b = 1 := one hb
    simp only [e,one_mul]
    exact sub_le_iff_le_add'.mp (le_max_right ..)
  intro b hb
  have e : f b = 0 := zero hb
  simp only [e,zero_mul,add_zero]

/-- The station bound, choice of marker and interpolation are uniform
even when several records over the same base realize the selected hit. -/
theorem threshold {S : Set Z} (compact : IsCompact S)
    {hit : Z → X} (ch : Continuous hit) {p : ℝ → X} (cp : Continuous p)
    {base : Z → B} (cb : Continuous base) {station : Z → ℝ} (cs : Continuous station)
    {T₀ : B → ℝ} (cT : Continuous T₀) {U : Set B} (oU : IsOpen U)
    {t δ : ℝ} {marker : ℝ → Prop} (freq : ∃ᶠ r in 𝓝 t, marker r)
    (atP : ∀ z ∈ S, hit z = p t → base z ∈ U ∧ |station z - T₀ (base z)| < δ)
    (high : ℝ) :
    ∃ (r : ℝ) (T : B → ℝ), marker r ∧ Continuous T ∧
      (∀ b, T₀ b ≤ T b) ∧ (∀ b, b ∉ U → high ≤ T b) ∧
      ∀ z ∈ S, hit z ∈ p '' Icc t r →
        |station z - T (base z)| < δ := by
  let G := base ⁻¹' U ∩ {z | |station z - T₀ (base z)| < δ}
  have good : IsOpen G := (oU.preimage cb).inter
    (isOpen_lt (cs.sub (cT.comp cb)).abs continuous_const)
  obtain ⟨r,mr,ok⟩ := (freq.and_eventually (short_segment compact good ch cp atP)).exists
  let C := base '' (S ∩ hit ⁻¹' (p '' Icc t r))
  have cC : IsCompact C := (compact.inter_right
    ((isCompact_Icc.image cp).isClosed.preimage ch)).image cb
  have sub : C ⊆ U := by
    rintro _ ⟨z,⟨hz,h⟩,rfl⟩
    exact (ok z hz h).1
  obtain ⟨T,cont,above,out,eq⟩ := raise_threshold cC oU sub cT high
  refine ⟨r,T,mr,cont,above,out,fun z hz h => ?_⟩
  rw [eq (show base z ∈ C from ⟨z,⟨hz,h⟩,rfl⟩)]
  exact (ok z hz h).2

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## SweepWindow -/
section

/-!
# Persistence of the order restrictions

The pointwise condition uses the open alternative B < R. Equality is
impossible on an actual record. Keeping this disjunct strict makes the
projection argument work even at a limit of many contacts.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set

def Window (T₀ R B : ℝ) (later redMinus bluePlus redOK : Prop) : Prop :=
  (R < T₀ ∧ ¬redMinus) ∨
    (T₀ < R ∧ redOK ∧ (B < R ∨ ¬later ∨ ¬redMinus ∧ ¬bluePlus))

variable {Z F : Type*} [TopologicalSpace Z] [TopologicalSpace F]

theorem window_open {T₀ R B : Z → ℝ} {later redMinus bluePlus redOK : Z → Prop}
    (c : Continuous T₀) (cr : Continuous R) (cb : Continuous B)
    (lc : IsClosed {z | later z}) (rc : IsClosed {z | redMinus z})
    (bc : IsClosed {z | bluePlus z}) (ro : IsOpen {z | redOK z}) :
    IsOpen {z | Window (T₀ z) (R z) (B z) (later z) (redMinus z) (bluePlus z) (redOK z)} :=
  ((isOpen_lt cr c).inter rc.isOpen_compl).union
    ((isOpen_lt c cr).inter (ro.inter ((isOpen_lt cb cr).union
      (lc.isOpen_compl.union (rc.isOpen_compl.inter bc.isOpen_compl)))))

theorem whole_fiber [CompactSpace Z] [T2Space F] {f : Z → F}
    (cf : Continuous f) {g : Z → Prop} (ho : IsOpen {z | g z}) :
    ∃ U : Set F, IsOpen U ∧ ∀ b, b ∈ U ↔ ∀ z, f z = b → g z := by
  refine ⟨(f '' {z | g z}ᶜ)ᶜ,(ho.isClosed_compl.isCompact.image cf).isClosed.isOpen_compl,?_⟩
  intro b
  constructor
  · intro h z eq
    by_contra hn
    exact h ⟨z,hn,eq⟩
  rintro h ⟨z,hn,e⟩
  exact hn (h z e)

/-- Perturbing one station by less than a quarter of the gap
leaves the other station strictly on the same side. -/
theorem near_order {σ T R P : ℝ} (hs : 0 < σ) (hp : |P-T| < σ/4) (gap : σ ≤ |P-R|) :
    (R < P ∧ R < T) ∨ (P < R ∧ T < R) := by
  rcases (sub_ne_zero.mp (abs_pos.mp (hs.trans_le gap))).lt_or_gt with h|h
  · rw [abs_of_neg (sub_neg.mpr h)] at gap
    exact .inr ⟨h,by linarith only [gap,hs,(abs_lt.mp hp).1]⟩
  rw [abs_of_pos (sub_pos.mpr h)] at gap
  exact .inl ⟨h,by linarith only [gap,hs,(abs_lt.mp hp).2]⟩

end Tame.Ray.Box.Mixed.Sweep
end

/-! ## ArmEndSign -/
section

/-! A sign on the incoming side of a planar interval controls every
approach to it. An opposite departure exactly at the first contact
must lie on the exterior side of the interval. -/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}

namespace Incoming
variable {a y : ℝ} {rev : Bool}

theorem on_arm (h : Incoming K H d a rev) (sj : SectionInterval K P J)
    (hp : IsClosed P) (eq : P = {x | H x = d}) (ha : K.curve a ∈ J) : ArmEnd K H d J rev := by
  intro x q y order off hy
  obtain ⟨b,hb,by',arc⟩ := h.final_arc sj hp eq ha hy
  have flat (u) (hu : u ∈ uIcc b y) : H (K.curve u) = d := by
    have on := sj.on_plane (arc _ hu)
    rw [eq] at on
    exact on
  have outside : x ∉ uIcc b y := fun hx => off (arc _ hx)
  cases rev
  · simp only [Bool.false_eq_true,↓reduceIte] at order by'
    rw [uIcc_of_le by'] at outside
    have xb : x < b := lt_of_not_ge (fun e => outside ⟨e,(order.1.trans order.2.1).le⟩)
    have marker (u : ℝ) (hu : u < b) : ∃ m ∈ uIoo u y, d < H (K.curve m) := by
      obtain ⟨m,⟨mb,pos⟩,um⟩ := (hb.and_eventually (lt_mem_nhds hu)).exists
      rw [uIoo_of_lt (hu.trans_le by')]
      exact ⟨m,⟨um,lt_of_lt_of_le mb by'⟩,pos⟩
    refine ⟨marker x xb,fun neg => ?_⟩
    rcases lt_or_ge q b with qb|bq
    · exact Or.inl (marker q qb)
    have qy := order.2.1
    have far : ∃ᶠ m in 𝓝 q, m < b ∧ H (K.curve m) < d := by
      refine (neg.and_eventually (gt_mem_nhds qy)).mono fun m hm => ⟨?_,hm.1⟩
      exact lt_of_not_ge fun e => hm.1.ne (flat m (by rw [uIcc_of_le by']; exact ⟨e,hm.2.le⟩))
    have e : b = q := bq.eq_or_lt.elim id (fun l => by
      obtain ⟨m,⟨lt,_⟩,gt⟩ := (far.and_eventually (lt_mem_nhds l)).exists
      exact (lt.not_ge gt.le).elim)
    subst b
    refine Or.inr ⟨hb.mono fun _ hu => hu.2,far.mono fun m hm => ⟨?_,hm.2⟩⟩
    rw [uIoo_of_gt (hm.1.trans qy)]
    exact ⟨hm.1,qy⟩
  · simp only [↓reduceIte] at order by'
    rw [uIcc_of_ge by'] at outside
    have bx : b < x := lt_of_not_ge (fun e => outside ⟨(order.1.trans order.2.1).le,e⟩)
    have marker (u : ℝ) (hu : b < u) : ∃ m ∈ uIoo u y, d < H (K.curve m) := by
      obtain ⟨m,⟨bm,pos⟩,mu⟩ := (hb.and_eventually (gt_mem_nhds hu)).exists
      rw [uIoo_of_gt (by'.trans_lt hu)]
      exact ⟨m,⟨lt_of_le_of_lt by' bm,mu⟩,pos⟩
    refine ⟨marker x bx,fun neg => ?_⟩
    rcases lt_or_ge b q with bq|qb
    · exact Or.inl (marker q bq)
    have yq := order.1
    have far : ∃ᶠ m in 𝓝 q, b < m ∧ H (K.curve m) < d := by
      refine (neg.and_eventually (lt_mem_nhds yq)).mono fun m hm => ⟨?_,hm.1⟩
      exact lt_of_not_ge fun e => hm.1.ne (flat m (by rw [uIcc_of_ge by']; exact ⟨hm.2.le,e⟩))
    have e : q = b := qb.eq_or_lt.elim id (fun l => by
      obtain ⟨m,⟨gt,_⟩,lt⟩ := (far.and_eventually (gt_mem_nhds l)).exists
      exact (lt.not_ge gt.le).elim)
    subst b
    refine Or.inr ⟨hb.mono fun _ hu => hu.2,far.mono fun m hm => ⟨?_,hm.2⟩⟩
    rw [uIoo_of_lt (yq.trans hm.1)]
    exact ⟨yq,hm.1⟩

end Incoming
end Tame.Ray.Box
end

/-! ## ArmEnds -/
section

/-!
# The sign at the final end of each directed arm

For either traversal direction at least one sign must be available.
When a sign fails for both directions, the complementary closed
half-space contains a neighborhood of every point of the section.
-/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}

theorem arm_end_side (hp : IsClosed P) (eq : P = {x | H x = d})
    (sj : SectionInterval K P J) (rev : Bool)
    (f : ¬ ArmEnd K H d J rev) {t : ℝ} (ht : K.curve t ∈ J) :
    ∀ᶠ s in 𝓝 t, (if rev then t < s else s < t) → H (K.curve s) ≤ d := by
  have miss : ¬ Incoming K H d t rev := fun h => f (h.on_arm sj hp eq ht)
  rw [Incoming,Filter.Frequently,not_not] at miss
  exact miss.mono fun _ h l => le_of_not_gt fun pos => h ⟨l,pos⟩

private theorem neg_eq (eq : P = {x | H x = d}) : P = {x | (-H) x = -d} := by
  rw [eq]
  ext x
  simp

theorem arm_end_nonpos (hp : IsClosed P) (eq : P = {x | H x = d})
    (sj : SectionInterval K P J) (f : ¬ ArmEnd K H d J false)
    (b : ¬ ArmEnd K H d J true) :
    ∀ t, K.curve t ∈ J → ∀ᶠ s in 𝓝 t, H (K.curve s) ≤ d := by
  intro t ht
  filter_upwards [arm_end_side hp eq sj false f ht,arm_end_side hp eq sj true b ht] with s hf hb
  rcases lt_trichotomy s t with h|h|h
  · exact hf h
  · subst s
    have on := sj.on_plane ht
    rw [eq] at on
    exact le_of_eq on
  exact hb h

theorem arm_end_nonneg (hp : IsClosed P) (E : PlaneEquation P) (sj : SectionInterval K P J)
    (f : ¬ ArmEnd K (-E.H) (-E.d) J false) (b : ¬ ArmEnd K (-E.H) (-E.d) J true) :
    ∀ t, K.curve t ∈ J → ∀ᶠ s in 𝓝 t, E.d ≤ E.H (K.curve s) := by
  intro t ht
  simpa only [LinearMap.neg_apply, neg_le_neg_iff] using
    arm_end_nonpos hp (neg_eq E.plane) sj f b t ht

theorem arm_end_choice (hp : IsClosed P) (E : PlaneEquation P)
    (sj : SectionInterval K P J) (rev : Bool) :
    ArmEnd K E.H E.d J rev ∨ ArmEnd K (-E.H) (-E.d) J rev := by
  by_contra! bad
  have localFlat (t : ℝ) (ht : K.curve t ∈ J) :
      ∀ᶠ s in 𝓝 t, (if rev then t < s else s < t) → K.curve s ∈ P := by
    filter_upwards [arm_end_side hp E.plane sj rev bad.1 ht,
      arm_end_side hp (neg_eq E.plane) sj rev bad.2 ht] with s hf hb
    intro l
    rw [E.plane]
    exact le_antisymm (hf l) (neg_le_neg_iff.mp (hb l))
  apply bad.1
  intro x q y ord off hy
  exfalso
  have compact (u v : ℝ) : IsCompact (Icc u v ∩ K.curve ⁻¹' J) :=
    isCompact_Icc.inter_right ((sj.isClosed hp).preimage K.continuous)
  cases rev
  · simp only [Bool.false_eq_true,↓reduceIte] at ord localFlat
    obtain ⟨a,⟨⟨xa,ay⟩,ha⟩,least⟩ := (compact x y).exists_isLeast
      ⟨y,⟨(ord.1.trans ord.2.1).le,le_rfl⟩,hy⟩
    have lt : x < a := xa.lt_of_ne (fun e => off (e.symm ▸ ha))
    obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (localFlat a ha)
    obtain ⟨s,⟨xs,ls⟩,sa⟩ := exists_between (max_lt lt la) |>.imp fun _ ⟨h,h'⟩ =>
      And.intro (max_lt_iff.mp h) h'
    have inside : ∀ u ∈ uIcc a s, K.curve u ∈ P := by
      rw [uIcc_of_ge sa.le]
      intro u hu
      rcases hu.2.eq_or_lt with h|h
      · subst u; exact sj.on_plane ha
      exact sub (show u ∈ Ioo l r from ⟨ls.trans_le hu.1,h.trans ar⟩) h
    exact sa.not_ge (least (show s ∈ Icc x y ∩ K.curve ⁻¹' J from
      ⟨⟨xs.le,sa.le.trans ay⟩,sj.inside ha inside _ right_mem_uIcc⟩))
  · simp only [↓reduceIte] at ord localFlat
    obtain ⟨a,⟨⟨ya,ax⟩,ha⟩,last⟩ := (compact y x).exists_isGreatest
      ⟨y,⟨le_rfl,(ord.1.trans ord.2.1).le⟩,hy⟩
    have lt : a < x := ax.lt_of_ne (fun e => off (e ▸ ha))
    obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (localFlat a ha)
    obtain ⟨s,as',h⟩ := exists_between (lt_min lt ar)
    obtain ⟨sx,sr⟩ := lt_min_iff.mp h
    have inside : ∀ u ∈ uIcc a s, K.curve u ∈ P := by
      rw [uIcc_of_le as'.le]
      intro u hu
      rcases hu.1.eq_or_lt with h|h
      · subst u; exact sj.on_plane ha
      exact sub (show u ∈ Ioo l r from ⟨la.trans h,hu.2.trans_lt sr⟩) h
    exact as'.not_ge (last (show s ∈ Icc y x ∩ K.curve ⁻¹' J from
      ⟨⟨ya.trans as'.le,sx.le⟩,sj.inside ha inside _ right_mem_uIcc⟩))

end Tame.Ray.Box
end

/-! ## ArmUnique -/
section

/-! A nontrivial section has a planar segment on at least one side of
each lifted contact. -/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space}

theorem SectionInterval.one_flat_side (sj : SectionInterval K P J)
    (hp : IsClosed P) {t : ℝ} (ht : K.curve t ∈ J) :
    (∀ᶠ s in 𝓝 t, s ≤ t → K.curve s ∈ J) ∨
    (∀ᶠ s in 𝓝 t, t ≤ s → K.curve s ∈ J) := by
  have other : ∃ y, K.curve y ∈ J ∧ K.curve y ≠ K.curve t := by
    by_contra! all
    obtain ⟨u,_,_,eq,non⟩ := sj
    have same (x) (hx : x ∈ J) : x = K.curve t := by
      have inK : x ∈ range K.curve := (connectedComponentIn_subset (range K.curve ∩ P) (K.curve u) (eq ▸ hx)).1
      obtain ⟨y,rfl⟩ := inK
      exact all y hx
    exact non fun x hx y hy => (same x hx).trans (same y hy).symm
  obtain ⟨y,hy,diff⟩ := other
  obtain ⟨s,eq,arc⟩ := sj.lift_between hp ht hy
  have ne : s ≠ t := fun e => diff (eq.symm.trans (congrArg _ e))
  rcases ne.lt_or_gt with left|right
  · left
    rw [uIcc_of_ge left.le] at arc
    exact (lt_mem_nhds left).mono fun _ h h' => arc _ ⟨h.le,h'⟩
  right
  rw [uIcc_of_le right.le] at arc
  exact (gt_mem_nhds right).mono fun _ h h' => arc _ ⟨h',h.le⟩

end Tame.Ray.Box
end

/-! ## ArmEndInside -/
section

/-!
# The two fixed sections inside one turn of a lifted arm

When one end is outside a given section, any two positions on the
arm belonging to this section include the full subarc between them.
-/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space}

theorem SectionInterval.turn (sj : SectionInterval K P J) (hp : IsClosed P) {x : ℝ}
    (off : K.curve x ∉ J) :
    let B := Icc x (x+1) ∩ K.curve ⁻¹' J
    IsCompact B ∧ IsPreconnected B ∧ K.curve '' B = J := by
  have sub : J ⊆ range K.curve := by
    rw [sj.choose_spec.2.1]
    exact image_subset_range _ _
  have conn : IsPreconnected J := by
    rw [sj.choose_spec.2.2.1]
    exact isPreconnected_connectedComponentIn
  exact ⟨isCompact_Icc.inter_right ((sj.isClosed hp).preimage K.continuous),
    K.connected_turn (sj.isClosed hp) conn sub off,turn_image K sub x⟩

theorem SectionInterval.in_turn (sj : SectionInterval K P J) (hp : IsClosed P)
    {x s y : ℝ} (off : K.curve x ∉ J) (hs : K.curve s ∈ J) (hy : K.curve y ∈ J)
    (sx : s ∈ Ioo x (x+1)) (yx : y ∈ Ioo x (x+1)) :
    ∀ u ∈ uIcc s y, K.curve u ∈ J := by
  have sub := (sj.turn hp off).2.1.ordConnected.uIcc_subset
    (show s ∈ _ from ⟨Ioo_subset_Icc_self sx,hs⟩) (show y ∈ _ from ⟨Ioo_subset_Icc_self yx,hy⟩)
  exact fun _ h => (sub h).2

theorem ArmEnd.exterior_left {a x : ℝ} {I : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : ArmEnd K H d I false) (ha : K.curve a ∈ I) (xa : x < a)
    (outside : ∀ s ∈ Ioo x a, K.curve s ∉ I) : ∃ᶠ s in 𝓝 a, s ∈ Ioo x a ∧ d < H (K.curve s) := by
  intro no
  obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp no
  obtain ⟨s,low,sa⟩ := exists_between
    (max_lt (max_lt la xa) (show a-1 < a by linarith))
  obtain ⟨⟨ls,xs⟩,as'⟩ := (show (l < s ∧ x < s) ∧ a-1 < s by
    simpa only [max_lt_iff] using low)
  obtain ⟨q,sq,qa⟩ := exists_between sa
  obtain ⟨t,ht,pos⟩ := (h s q a ⟨sq,qa,by linarith⟩ (outside _ ⟨xs,sa⟩) ha).1
  rw [uIoo_of_lt sa] at ht
  exact sub (show t ∈ Ioo l r from ⟨ls.trans ht.1,ht.2.trans ar⟩) ⟨⟨xs.trans ht.1,ht.2⟩,pos⟩

theorem ArmEnd.exterior_right {b x : ℝ} {I : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : ArmEnd K H d I true) (hb : K.curve b ∈ I) (bx : b < x)
    (outside : ∀ s ∈ Ioo b x, K.curve s ∉ I) : ∃ᶠ s in 𝓝 b, s ∈ Ioo b x ∧ d < H (K.curve s) := by
  intro no
  obtain ⟨l,r,⟨lb,br⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp no
  obtain ⟨s,bs,high⟩ := exists_between
    (lt_min (lt_min br bx) (show b < b+1 by linarith))
  obtain ⟨⟨sr,sx⟩,sb⟩ := (show (s < r ∧ s < x) ∧ s < b+1 by
    simpa only [lt_min_iff] using high)
  obtain ⟨q,bq,qs⟩ := exists_between bs
  obtain ⟨t,ht,pos⟩ := (h s q b ⟨bq,qs,sb⟩ (outside _ ⟨bs,sx⟩) hb).1
  rw [uIoo_of_gt bs] at ht
  exact sub (show t ∈ Ioo l r from ⟨lb.trans ht.1,ht.2.trans sr⟩) ⟨⟨ht.1,ht.2.trans sx⟩,pos⟩


/-- The same two endpoints serve for either choice of the signs. -/
theorem SectionInterval.cuts (sj : SectionInterval K P J) (hp : IsClosed P)
    {x : ℝ} (off : K.curve x ∉ J)
    {H G : Space →ₗ[ℝ] ℝ} {d e : ℝ} (first : ArmEnd K H d J false) (last : ArmEnd K G e J true) :
    ∃ a b, x < a ∧ a < b ∧ b < x+1 ∧ J = K.curve '' Icc a b ∧
      (∃ᶠ s in 𝓝 a, s ∈ Ioo x a ∧ d < H (K.curve s)) ∧
      (∃ᶠ s in 𝓝 b, s ∈ Ioo b (x+1) ∧ e < G (K.curve s)) := by
  let B := Icc x (x+1) ∩ K.curve ⁻¹' J
  obtain ⟨compact,conn,im⟩ := sj.turn hp off
  have non : ¬ J.Subsingleton := sj.choose_spec.2.2.2
  rw [← im] at non
  have many : ¬ B.Subsingleton := fun h => non (h.image _)
  obtain ⟨s,hs,t,ht,ne⟩ := not_subsingleton_iff.mp many
  obtain ⟨a,ha,lo⟩ := compact.exists_isLeast ⟨s,hs⟩
  obtain ⟨b,hb,up⟩ := compact.exists_isGreatest ⟨t,ht⟩
  have ab : a < b := (lo hb).lt_of_ne fun e => ne
    (le_antisymm (((up hs).trans_eq e.symm).trans (lo ht))
      (((up ht).trans_eq e.symm).trans (lo hs)))
  have xa : x < a := ha.1.1.lt_of_ne fun eq => off (eq.symm ▸ (show K.curve a ∈ J from ha.2))
  have bx : b < x+1 := hb.1.2.lt_of_ne fun eq => by
    have on : K.curve b ∈ J := hb.2
    rw [eq,K.periodic] at on
    exact off on
  have band : B = Icc a b :=
    Subset.antisymm (fun _ h => ⟨lo h,up h⟩) (conn.ordConnected.out ha hb)
  refine ⟨a,b,xa,ab,bx,im.symm.trans (congrArg (K.curve '' ·) band),?_,?_⟩
  · exact first.exterior_left ha.2 xa fun y h hy =>
      h.2.not_ge (lo ⟨⟨h.1.le,h.2.le.trans ha.1.2⟩,hy⟩)
  exact last.exterior_right hb.2 bx fun y h hy =>
    h.1.not_ge (up ⟨⟨hb.1.1.trans h.1.le,h.2.le⟩,hy⟩)

end Tame.Ray.Box
end

/-! ## ArmBoundary -/
section

/-! Lift the last point of the first section and the first point of
the last section. Both endpoint signs occur arbitrarily close to these
points inside the intervening open gap. -/
namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P I J : Set Space} {x y : ℝ}

/-- The two equations refer to the same plane. Their normal directions
specify the signs to seek at the initial and final endpoints respectively. -/
def ArmBoundary (K : Knot) (I J : Set Space) {P : Set Space} (E F : PlaneEquation P)
    (x y : ℝ) : Prop :=
  ∃ a b : ℝ, ((x ≤ a ∧ a < b ∧ b ≤ y) ∨ (y ≤ b ∧ b < a ∧ a ≤ x)) ∧
    (∀ t ∈ uIcc x a, K.curve t ∈ I) ∧ (∀ t ∈ uIcc b y, K.curve t ∈ J) ∧
    (∀ t ∈ uIoo a b, K.curve t ∉ I ∧ K.curve t ∉ J) ∧
    (∃ᶠ t in 𝓝 a, t ∈ uIoo a b ∧ E.d < E.H (K.curve t)) ∧
    (∃ᶠ t in 𝓝 b, t ∈ uIoo a b ∧ F.d < F.H (K.curve t))

theorem arm_boundary_forward (hp : IsClosed P) (E F : PlaneEquation P)
    (si : SectionInterval K P I) (sj : SectionInterval K P J) (ne : I ≠ J)
    (hi : ¬ ArmEnd K (-E.H) (-E.d) I true)
    (hj : ¬ ArmEnd K (-F.H) (-F.d) J false)
    (hx : K.curve x ∈ I) (hy : K.curve y ∈ J) (xy : x < y) (yx : y < x + 1) :
    ArmBoundary K I J E F x y := by
  obtain ⟨a,⟨⟨xa,ay⟩,ha⟩,last⟩ :=
    (isCompact_Icc.inter_right ((si.isClosed hp).preimage K.continuous)).exists_isGreatest
      (show (Icc x y ∩ K.curve ⁻¹' I).Nonempty from ⟨x,⟨le_rfl,xy.le⟩,hx⟩)
  obtain ⟨b,⟨⟨xb,by'⟩,hb⟩,first⟩ :=
    (isCompact_Icc.inter_right ((sj.isClosed hp).preimage K.continuous)).exists_isLeast
      (show (Icc x y ∩ K.curve ⁻¹' J).Nonempty from ⟨y,⟨xy.le,le_rfl⟩,hy⟩)
  have ay' : a < y := ay.lt_of_ne (fun e => si.outside sj ne ha (e.symm ▸ hy))
  have xb' : x < b := xb.lt_of_ne (fun e => si.outside sj ne hx (e.symm ▸ hb))
  have offI : K.curve (y-1) ∉ I := by
    have eq : K.curve (y-1) = K.curve y := by simpa using (K.periodic (y-1)).symm
    rw [eq]
    exact sj.outside si ne.symm hy
  have offJ := si.outside sj ne hx
  have init := si.in_turn hp offI hx ha ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  have tail := sj.in_turn hp offJ hb hy ⟨xb',by'.trans_lt yx⟩ ⟨xy,yx⟩
  have ab : a < b := by
    by_contra! ge
    apply si.outside sj ne ha
    exact tail a (by rw [uIcc_of_le by']; exact ⟨ge,ay⟩)
  have gap (t) (ht : t ∈ Ioo a b) : K.curve t ∉ I ∧ K.curve t ∉ J := by
    have bound : t ∈ Icc x y := ⟨xa.trans ht.1.le,ht.2.le.trans by'⟩
    exact ⟨fun h => ht.1.not_ge (last (show t ∈ Icc x y ∩ K.curve ⁻¹' I from ⟨bound,h⟩)),
      fun h => ht.2.not_ge (first (show t ∈ Icc x y ∩ K.curve ⁻¹' J from ⟨bound,h⟩))⟩
  refine ⟨a,b,Or.inl ⟨xa,ab,by'⟩,init,tail,?_⟩
  rw [uIoo_of_lt ab]
  have head := (arm_end_choice hp E si true).resolve_right hi
  have tail' := (arm_end_choice hp F sj false).resolve_right hj
  exact ⟨gap,head.exterior_right ha ab (fun t ht => (gap t ht).1),
    tail'.exterior_left hb ab (fun t ht => (gap t ht).2)⟩

theorem arm_boundary (hp : IsClosed P) (E F : PlaneEquation P)
    (si : SectionInterval K P I) (sj : SectionInterval K P J) (ne : I ≠ J)
    (rev : Bool) (hi : ¬ ArmEnd K (-E.H) (-E.d) I (!rev))
    (hj : ¬ ArmEnd K (-F.H) (-F.d) J rev)
    (hx : K.curve x ∈ I) (hy : K.curve y ∈ J)
    (turn : if rev then y < x ∧ x < y+1 else x < y ∧ y < x+1) :
    ArmBoundary K I J E F x y := by
  cases rev
  · exact arm_boundary_forward hp E F si sj ne hi hj hx hy turn.1 turn.2
  obtain ⟨b,a,ord,tail,init,gap,pos,neg⟩ :=
    arm_boundary_forward hp F E sj si ne.symm hj hi hy hx turn.1 turn.2
  refine ⟨a,b,ord.symm,?_,?_,?_⟩
  · rwa [uIcc_comm]
  · rwa [uIcc_comm]
  rw [uIoo_comm]
  exact ⟨fun t h => (gap t h).symm,neg,pos⟩

end Tame.Ray.Box
end

/-! ## MixedGap -/
section

/-! Passage from the actual arm to the one-dimensional sign problem.
Endpoint contacts have planar neighborhoods on the exterior sides,
so a strict sign admitted on the whole curve occurs within the gap. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

structure Gap (h : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : Continuous h
  lt : a < b
  left : ∀ᶠ x in 𝓝 a, x ≤ a → h x = 0
  right : ∀ᶠ x in 𝓝 b, b ≤ x → h x = 0
  negative : ∃ᶠ x in 𝓝 a, x ∈ Ioo a b ∧ h x < 0
  positive : ∃ᶠ x in 𝓝 b, x ∈ Ioo a b ∧ 0 < h x

namespace Gap
variable {a b : ℝ} {h : ℝ → ℝ} (g : Gap h a b)
include g

theorem relative {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᶠ s in 𝓝 t, h s ≠ 0 → s ∈ Ioo a b := by
  have left : ∀ᶠ s in 𝓝 t, h s ≠ 0 → a < s := by
    rcases ht.1.eq_or_lt with e|lt
    · subst t
      exact g.left.mono fun _ zero non => lt_of_not_ge fun le => non (zero le)
    exact (lt_mem_nhds lt).mono fun _ x _ => x
  have right : ∀ᶠ s in 𝓝 t, h s ≠ 0 → s < b := by
    rcases ht.2.eq_or_lt with e|lt
    · subst t
      exact g.right.mono fun _ zero non => lt_of_not_ge fun le => non (zero le)
    exact (gt_mem_nhds lt).mono fun _ x _ => x
  exact (left.and right).mono fun _ f ne => ⟨f.1 ne,f.2 ne⟩

end Gap

variable {K : Knot} {P I J : Set Space}

theorem gap_of_markers (hp : IsClosed P) (E : PlaneEquation P)
    (si : SectionInterval K P I) (sj : SectionInterval K P J)
    {a b : ℝ} (lt : a < b) (ha : K.curve a ∈ I) (hb : K.curve b ∈ J)
    (neg : ∃ᶠ t in 𝓝 a, t ∈ Ioo a b ∧ E.H (K.curve t) < E.d)
    (pos : ∃ᶠ t in 𝓝 b, t ∈ Ioo a b ∧ E.d < E.H (K.curve t)) :
    Gap (fun t => E.H (K.curve t) - E.d) a b := by
  have flat {L : Set Space} (s : SectionInterval K P L) {t} (ht : K.curve t ∈ L) :
      E.H (K.curve t) = E.d := by
    have on := s.on_plane ht
    rw [E.plane] at on
    exact on
  refine ⟨(E.H.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const,
    lt,?_,?_,neg.mono (fun _ u => ⟨u.1,sub_neg.mpr u.2⟩),
    pos.mono (fun _ u => ⟨u.1,sub_pos.mpr u.2⟩)⟩
  · rcases si.one_flat_side hp ha with low|high
    · exact low.mono fun _ h le => sub_eq_zero.mpr (flat si (h le))
    obtain ⟨t,⟨ht,below⟩,inside⟩ := (neg.and_eventually high).exists
    exact (below.ne (flat si (inside ht.1.le))).elim
  rcases sj.one_flat_side hp hb with low|high
  · obtain ⟨t,⟨ht,above⟩,inside⟩ := (pos.and_eventually low).exists
    exact (above.ne' (flat sj (inside ht.2.le))).elim
  exact high.mono fun _ h le => sub_eq_zero.mpr (flat sj (h le))

end
end Tame.Ray.Box.Mixed
end

/-! ## MarkerOrder -/
section

/-!
# Marker order on one lifted turn

Either orientation of a strictly ordered six-tuple is stable under small
independent changes of its entries. Moving the initial time back one
period brings the reverse order into the existing cyclic reading lemma.
-/

namespace Tame.Triangle
open Filter Topology

def MarkerOrder (e i j f g t : ℝ) : Prop :=
  (e < i ∧ i < j ∧ j < f ∧ f < g ∧ g < t ∧ t < e+1) ∨
  (t < g ∧ g < f ∧ f < j ∧ j < i ∧ i < e ∧ e < t+1)

def MarkedOrder (b : Bool) (e m q f g t : ℝ) : Prop :=
  MarkerOrder e (if b then m else q) (if b then q else m) f g t

variable {e i j f g t : ℝ}

def Inserted (b : Bool) (m : ℝ) (p : Fin 5 → ℝ) : Prop :=
  MarkedOrder b (p 0) m (p 1) (p 2) (p 3) (p 4)

theorem Inserted.stable {p : Fin 5 → ℝ} {b : Bool} {m : ℝ} (h : Inserted b m p) :
    ∀ᶠ v in 𝓝 p, Inserted b m v := by
  have op : IsOpen {v | Inserted b m v} := by
    unfold Inserted MarkedOrder MarkerOrder
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Set.ofPred_or,Set.ofPred_and]
    all_goals
      apply IsOpen.union <;> repeat' apply IsOpen.inter
      all_goals apply isOpen_lt <;> fun_prop
  exact op.mem_nhds h

theorem read_marker {K : Knot} (ord : MarkerOrder e i j f g t)
    (hex : Minor.Certified ![K.curve e,K.curve i,K.curve j,K.curve f,K.curve g,K.curve t]) :
    Minor.HasCertificate K := by
  rcases ord with h | ⟨tg,gf,fj,ji,ie,et⟩
  · exact Directions.ordered_hex (Or.inl h) hex
  · have per : K.curve (e-1) = K.curve e := by
      simpa only [sub_add_cancel] using (K.periodic (e-1)).symm
    rw [← per] at hex
    exact Directions.ordered_hex (Or.inr ⟨sub_lt_iff_lt_add.mpr et,tg,gf,fj,ji,
      by simpa only [sub_add_cancel] using ie⟩) hex

end Tame.Triangle
end

/-! ## MarkerNeighborhood -/
section

/-!
# Five contacts and an inserted marker

The five lifted times may run in either direction. Retaining the strict
order and a span shorter than a period keeps the image vertices distinct,
including for times that straddle the chosen origin of the period.
-/

namespace Tame.Triangle
open Set Filter Topology

def FiveOrder (p : Fin 5 → ℝ) : Prop :=
  (StrictMono p ∧ p 4 < p 0 + 1) ∨ (StrictAnti p ∧ p 0 < p 4 + 1)

theorem FiveOrder.forward {a b c d e : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (span : e < a + 1) :
    FiveOrder ![a,b,c,d,e] := by
  refine .inl ⟨Fin.strictMono_iff_lt_succ.mpr ?_,span⟩
  intro i
  fin_cases i <;> assumption

theorem FiveOrder.backward {a b c d e : ℝ}
    (ba : b < a) (cb : c < b) (dc : d < c) (ed : e < d) (span : a < e + 1) :
    FiveOrder ![a,b,c,d,e] := by
  refine .inr ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,span⟩
  intro i
  fin_cases i <;> assumption

variable {p : Fin 5 → ℝ}

/-- Keep the direction of traversal together with its one-period bound. -/
def InOrder (rev : Bool) (p : Fin 5 → ℝ) : Prop :=
  if rev then StrictAnti p ∧ p 0 < p 4 + 1 else StrictMono p ∧ p 4 < p 0 + 1

theorem InOrder.five {rev : Bool} (h : InOrder rev p) : FiveOrder p := by
  cases rev
  · exact Or.inl h
  exact Or.inr h

theorem InOrder.stable {rev : Bool} (h : InOrder rev p) : ∀ᶠ q in 𝓝 p, InOrder rev q := by
  have keep : ∀ᶠ q in 𝓝 p, ∀ i j, p i < p j → q i < q j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases lt : p i < p j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt lt).mono fun _ hl _ => hl
    exact Eventually.of_forall fun _ hl => (lt hl).elim
  have width {i j : Fin 5} (lt : p i < p j + 1) : ∀ᶠ q in 𝓝 p, q i < q j + 1 :=
    (continuous_apply i).continuousAt.eventually_lt
      ((continuous_apply j).add continuous_const).continuousAt lt
  cases rev
  · filter_upwards [keep,width h.2] with q hq hw
    exact ⟨fun _ _ ij => hq _ _ (h.1 ij),hw⟩
  · filter_upwards [keep,width h.2] with q hq hw
    exact ⟨fun _ _ ij => hq _ _ (h.1 ij),hw⟩

theorem FiveOrder.stable (h : FiveOrder p) : ∀ᶠ q in 𝓝 p, FiveOrder q := by
  rcases h with inc | dec
  · exact (InOrder.stable (rev := false) inc).mono fun _ h => h.five
  exact (InOrder.stable (rev := true) dec).mono fun _ h => h.five

theorem FiveOrder.pair (h : FiveOrder p) {i j : Fin 5} (ij : i < j) :
    p i < p j ∧ p j < p i + 1 ∨ p j < p i ∧ p i < p j + 1 := by
  rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
  · exact Or.inl ⟨inc ij,(inc.monotone (show j ≤ 4 by omega)).trans_lt
      (span.trans_le (add_le_add_left (inc.monotone (Fin.zero_le i)) 1))⟩
  · exact Or.inr ⟨dec ij,(dec.antitone (Fin.zero_le i)).trans_lt
      (span.trans_le (add_le_add_left (dec.antitone (show j ≤ 4 by omega)) 1))⟩

theorem FiveOrder.injective (h : FiveOrder p) (K : Knot) : Function.Injective (K.curve ∘ p) := by
  have sep (i j : Fin 5) (ij : i < j) : K.curve (p i) ≠ K.curve (p j) := by
    rcases h.pair ij with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · exact Ray.knot_distinct K lo hi
    exact (Ray.knot_distinct K lo hi).symm
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun gt => sep j i gt eq.symm))
    (le_of_not_gt (fun lt => sep i j lt eq))

theorem FiveOrder.marked {m : ℝ} (h : FiveOrder p) (insertion : m ∈ uIoo (p 1) (p 2)) :
    MarkerOrder (p 0) (p 1) m (p 2) (p 3) (p 4) := by
  rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
  · rw [uIoo_of_lt (inc (by decide : (1 : Fin 5) < 2))] at insertion
    exact Or.inl ⟨inc (by decide),insertion.1,insertion.2,inc (by decide),inc (by decide),span⟩
  · rw [uIoo_of_gt (dec (by decide : (1 : Fin 5) < 2))] at insertion
    exact Or.inr ⟨dec (by decide),dec (by decide),insertion.1,insertion.2,dec (by decide),span⟩

theorem FiveOrder.before {m : ℝ} (h : FiveOrder p) (insertion : m ∈ uIoo (p 0) (p 1)) :
    MarkerOrder (p 0) m (p 1) (p 2) (p 3) (p 4) := by
  rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
  · rw [uIoo_of_lt (inc (by decide : (0 : Fin 5) < 1))] at insertion
    exact Or.inl ⟨insertion.1,insertion.2,inc (by decide),inc (by decide),inc (by decide),span⟩
  · rw [uIoo_of_gt (dec (by decide : (0 : Fin 5) < 1))] at insertion
    exact Or.inr ⟨dec (by decide),dec (by decide),dec (by decide),insertion.1,insertion.2,span⟩

end Tame.Triangle
end

/-! ## PicEqOrder -/
section

/-!
# From the collapsed six times to an ordered five-tuple

Read the nearer hit first. When that hit is the blue one, the order of
traversal is reversed. Add one period to E to keep all lifted times in
a single turn and the other four vertices at their recorded times.
-/
namespace Tame.Ray.Box
noncomputable section

def fiveIdx (rev : Bool) : Fin 5 → Fin 6 :=
  if rev then ![0,5,4,3,2] else ![0,2,3,4,5]

def fiveTimes (t : Fin 6 → ℝ) (rev : Bool) : Fin 5 → ℝ :=
  fun j => t (fiveIdx rev j) + if rev ∧ j = 0 then 1 else 0

theorem curve_fiveTimes (K : Knot) (t : Fin 6 → ℝ) (rev : Bool) (j : Fin 5) :
    K.curve (fiveTimes t rev j) = K.curve (t (fiveIdx rev j)) := by
  unfold fiveTimes
  split
  · exact K.periodic _
  · rw [add_zero]

theorem fiveTimes_continuous (rev : Bool) : Continuous (fun t => fiveTimes t rev) :=
  continuous_pi fun j => (continuous_apply (fiveIdx rev j)).add continuous_const

theorem ScaleArray.clock_order {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)
    {m n k : ℕ} (z : (A.test m n k).S) :
    let t := A.clock6 z
    t 0 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧ t 5 < t 0 + 1 := by
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono (A.clock6 z) := fit.order
  exact ⟨ord (by decide),ord (by decide),ord (by decide),ord (by decide),fit.width⟩

theorem fiveTimes_order {t : Fin 6 → ℝ}
    (ord : t 0 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧ t 5 < t 0 + 1) (rev : Bool) :
    Triangle.InOrder rev (fiveTimes t rev) := by
  obtain ⟨h₀,h₂,h₃,h₄,h₅⟩ := ord
  cases rev
  · refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
    · intro i
      fin_cases i <;> simp [fiveTimes,fiveIdx,h₀,h₂,h₃,h₄]
    · simpa [fiveTimes,fiveIdx] using h₅
  · refine ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,?_⟩
    · intro i
      fin_cases i <;> simp [fiveTimes,fiveIdx,h₅,h₄,h₃,h₂]
    · simpa [fiveTimes,fiveIdx] using h₀

theorem fiveOrder {t : Fin 6 → ℝ}
    (ord : t 0 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧ t 5 < t 0 + 1) (rev : Bool) :
    Triangle.FiveOrder (fiveTimes t rev) :=
  (fiveTimes_order ord rev).five

end
end Tame.Ray.Box
end

/-! ## SignSlot -/
section

/-! In nearer-first traversal, the six angular columns correspond
to Q, E, G, F, E, T. Both front positions limit to E. -/
namespace Tame.Ray.Box

def slot : Fin 6 → Fin 5 := ![1,0,3,2,0,4]

theorem slot_ne {i j : Fin 6} (ij : i < j) (na : ¬ (i = 1 ∧ j = 4)) :
    slot i ≠ slot j := by
  revert na ij j i
  decide

end Tame.Ray.Box
end

/-! ## ReadSigns -/
section

/-! Read angular labels in the order corresponding to the nearer hit.
Reversing traversal swaps the signed requests as well as the label order. -/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

def mirrorLabel : Fin 6 → Fin 6 := ![5,4,3,2,1,0]
def firstLabel (rev : Bool) (i j : Fin 6) := if rev then mirrorLabel j else i
def lastLabel (rev : Bool) (i j : Fin 6) := if rev then mirrorLabel i else j
def readLabel (rev : Bool) (i : Fin 6) := if rev then mirrorLabel i else i

theorem mirror_orient (i) : Model.orient (mirrorLabel i) = Model.orient i := by
  fin_cases i <;> simp [Model.orient,mirrorLabel]

theorem read_order (rev : Bool) {i j : Fin 6} (lt : i < j) (ab : ¬(i=1 ∧ j=4))
    (wz : ¬(i=2 ∧ j=3)) :
    let u := firstLabel rev i j
    let v := lastLabel rev i j
    u < v ∧ ¬(u=1 ∧ v=4) ∧ ¬(u=2 ∧ v=3) := by
  revert wz ab lt j i rev
  decide

theorem read_clock (t : Fin 6 → ℝ) (eq : t 1 = t 0) (rev : Bool) (i : Fin 6) :
    fiveTimes t rev (slot (readLabel rev i)) = t (modelToCyclic i) ∨
      fiveTimes t rev (slot (readLabel rev i)) = t (modelToCyclic i) + 1 := by
  cases rev <;> fin_cases i <;>
    simp [fiveTimes, fiveIdx, slot, readLabel, mirrorLabel, modelToCyclic, eq]

theorem read_curve (K : Knot) (t : Fin 6 → ℝ) (eq : t 1 = t 0) (rev : Bool) (i : Fin 6) :
    K.curve (fiveTimes t rev (slot (readLabel rev i))) = K.curve (t (modelToCyclic i)) := by
  rcases read_clock t eq rev i with e|e
  · rw [e]
  · rw [e,K.periodic]

theorem actual_side {K : Knot} {P : Set Space} (E : PlaneEquation P)
    {s t u : ℝ} (eq : u = t ∨ u = t+1)
    (h : Displacement.upAt (fun x => s * (E.H (K.curve x) - E.d)) t) :
    ∃ᶠ x in 𝓝 u, 0 < s * (E.H (K.curve x) - E.d) := by
  have freq : ∃ᶠ x in 𝓝 t, 0 < s * (E.H (K.curve x) - E.d) :=
    mem_closure_iff_frequently.mp h
  rcases eq with rfl|rfl
  · exact freq
  intro no
  have conv := (show Continuous (fun y : ℝ => y+1) by fun_prop).tendsto t
  obtain ⟨y,hy,contra⟩ := (freq.and_eventually (conv.eventually no)).exists
  change ¬ 0 < s * (E.H (K.curve (y+1)) - E.d) at contra
  rw [K.periodic y] at contra
  exact contra hy

theorem read_side {K : Knot} {P : Set Space} (E : PlaneEquation P)
    {t : Fin 6 → ℝ} (eq : t 1 = t 0) (rev : Bool) (i : Fin 6) {s : ℝ}
    (h : Displacement.upAt (fun x => s * (E.H (K.curve x) - E.d)) (t (modelToCyclic i))) :
    ∃ᶠ x in 𝓝 (fiveTimes t rev (slot (readLabel rev i))), 0 < s * (E.H (K.curve x) - E.d) :=
  actual_side E (read_clock t eq rev i) h

def PlaneEquation.flip {P : Set Space} (E : PlaneEquation P) : PlaneEquation P where
  H := -E.H
  d := -E.d
  n := -E.n
  normalized := by simp [E.normalized]
  plane := by simp [E.plane]

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def lateTrim : Prop :=
  ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k)))

theorem allowed_pairs (ht : c.lateTrim) : ¬ (c.i = 1 ∧ c.j = 4) ∧ ¬ (c.i = 2 ∧ c.j = 3) := by
  obtain ⟨k,hk⟩ := ht.exists
  obtain ⟨si,sj⟩ := c.active_pair k
  obtain ⟨_,front,rear⟩ := hk _ (c.signed k).1
  constructor
  · rintro ⟨ei,ej⟩
    rw [ei] at si
    rw [ej] at sj
    exact front ⟨sj,si⟩
  rintro ⟨ei,ej⟩
  rw [ei] at si
  rw [ej] at sj
  exact rear ⟨sj,si⟩

theorem labels (ht : c.lateTrim) (rev : Bool) :
    let u := firstLabel rev c.i c.j
    let v := lastLabel rev c.i c.j
    u < v ∧ ¬(u=1 ∧ v=4) ∧ ¬(u=2 ∧ v=3) :=
  read_order rev c.limiting_signs.1 (c.allowed_pairs ht).1 (c.allowed_pairs ht).2

end ScaleArray.Cluster
end
end Tame.Ray.Box
end

/-! ## MixedDirected -/
section

/-! Read a mixed arm as an increasing parameter interval, even if the
actual curve parameter is decreasing along this arm. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

def orientTime (rev : Bool) (x : ℝ) : ℝ := if rev then -x else x

theorem Gap.reverse {h : ℝ → ℝ} {a b : ℝ} (g : Gap h a b) :
    Gap (fun t => - h (-t)) (-b) (-a) := by
  refine ⟨(g.cont.comp continuous_neg).neg, neg_lt_neg g.lt,?_,?_,?_,?_⟩
  · have cv : Tendsto (fun t : ℝ => -t) (𝓝 (-b)) (𝓝 b) := by
      simpa using (continuous_neg.tendsto (-b))
    filter_upwards [cv.eventually g.right] with x hx
    intro le
    rw [hx (by linarith), neg_zero]
  · have cv : Tendsto (fun t : ℝ => -t) (𝓝 (-a)) (𝓝 a) := by
      simpa using (continuous_neg.tendsto (-a))
    filter_upwards [cv.eventually g.left] with x hx
    intro le
    rw [hx (by linarith), neg_zero]
  · intro bad
    have cv : Tendsto (fun t : ℝ => -t) (𝓝 b) (𝓝 (-b)) := continuous_neg.tendsto b
    obtain ⟨x,⟨hx,gt⟩,no⟩ := (g.positive.and_eventually (cv.eventually bad)).exists
    apply no
    exact ⟨⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩, by simpa using gt⟩
  intro bad
  have cv : Tendsto (fun t : ℝ => -t) (𝓝 a) (𝓝 (-a)) := continuous_neg.tendsto a
  obtain ⟨x,⟨hx,lt⟩,no⟩ := (g.negative.and_eventually (cv.eventually bad)).exists
  apply no
  exact ⟨⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩, by simpa using lt⟩

variable {K : Knot} {P I J : Set Space} {x y : ℝ}

theorem gap_on_arm (hp : IsClosed P) (E : PlaneEquation P)
    (si : SectionInterval K P I) (sj : SectionInterval K P J) (ne : I ≠ J)
    (rev : Bool) (hi : ¬ ArmEnd K E.H E.d I (!rev))
    (hj : ¬ ArmEnd K (-E.H) (-E.d) J rev)
    (hx : K.curve x ∈ I) (hy : K.curve y ∈ J)
    (turn : if rev then y < x ∧ x < y+1 else x < y ∧ y < x+1) :
    ∃ a b : ℝ, ((x ≤ a ∧ a < b ∧ b ≤ y) ∨ (y ≤ b ∧ b < a ∧ a ≤ x)) ∧
      (∀ t ∈ uIcc x a, K.curve t ∈ I) ∧ (∀ t ∈ uIcc b y, K.curve t ∈ J) ∧
      (∀ t ∈ uIoo a b, K.curve t ∉ I ∧ K.curve t ∉ J) ∧
      Gap (fun t => E.H (K.curve (orientTime rev t)) - E.d)
        (orientTime rev a) (orientTime rev b) := by
  have hi' : ¬ ArmEnd K (-E.flip.H) (-E.flip.d) I (!rev) := by
    simpa only [PlaneEquation.flip,neg_neg] using hi
  obtain ⟨a,b,ord,init,tail,gap,neg,pos⟩ := arm_boundary hp E.flip E si sj ne rev hi' hj hx hy turn
  have ha := init a right_mem_uIcc
  have hb := tail b left_mem_uIcc
  refine ⟨a,b,ord,init,tail,gap,?_⟩
  cases rev
  · have ab : a < b := by
      rcases ord with o|⟨yb,ba,ax⟩
      · exact o.2.1
      exact ((yb.trans_lt (ba.trans_le ax)).not_ge turn.1.le).elim
    rw [uIoo_of_lt ab] at neg pos
    exact gap_of_markers hp E si sj ab ha hb
      (neg.mono fun _ h => ⟨h.1,neg_lt_neg_iff.mp h.2⟩) pos
  have ba : b < a := by
    rcases ord with ⟨xa,ab,by'⟩|o
    · exact ((xa.trans_lt (ab.trans_le by')).not_ge turn.1.le).elim
    exact o.2.1
  rw [uIoo_of_gt ba] at neg pos
  have g := gap_of_markers hp E.flip sj si ba hb ha
    (pos.mono fun _ h => ⟨h.1,neg_lt_neg h.2⟩) neg
  simpa only [PlaneEquation.flip,LinearMap.neg_apply,neg_sub_neg,neg_sub,orientTime,↓reduceIte]
    using g.reverse

end
end Tame.Ray.Box.Mixed
end

/-! ## LateralAccess -/
section

/-!
# Access on a fixed plane

A straddling point supplies both strict transverse signs in the plane.
-/

namespace Tame.Triangle
open Set Filter Topology Ray.Box.Rear

theorem straddle_access {K : Knot} {P : Set Space} {X : Space →ₗ[ℝ] ℝ}
    {a : ℝ} {O : Space} {t : ℝ} (xo : X O = a) (xt : X (K.curve t) = a)
    (some : ∃ p ∈ P, X p ≠ a) (str : Straddles K P O t) :
    (∀ᶠ u in 𝓝 t, K.curve u ∈ P) ∧ (∃ᶠ u in 𝓝 t, X (K.curve u) < a) ∧
      (∃ᶠ u in 𝓝 t, a < X (K.curve u)) := by
  obtain ⟨p,hp,off⟩ := some
  have both := str.2 X (by rw [map_sub,xt,xo,sub_self])
    ⟨p,hp,by rw [map_sub,xo]; exact sub_ne_zero.mpr off⟩
  refine ⟨mem_interior_iff_mem_nhds.mp str.1,?_,?_⟩
  · intro never
    obtain ⟨u,hu,_,neg⟩ := (both _ never).1
    rw [map_sub,xo] at neg
    exact hu (sub_neg.mp neg)
  · intro never
    obtain ⟨u,hu,_,pos⟩ := (both _ never).2
    rw [map_sub,xo] at pos
    exact hu (sub_pos.mp pos)

end Tame.Triangle
end

/-! ## LateralSpan -/
section

/-!
# Full span after lateral displacement

Correct the station functional by subtracting its response to motion
along n. The residual lateral displacement then separates the two
displaced edge vectors, and the off-plane point supplies the third
independent direction.
-/

namespace Tame.Triangle

theorem lateral_span {P : Fin 5 → Space} {h : Fin 5 → ℝ} {L X H : Space →ₗ[ℝ] ℝ}
    {M n : Space} {c d a : ℝ} (plane : ∀ i, H (P i) = d) (line : ∀ i, X (P i) = a)
    (off : H M ≠ d) (hn : H n = 0) (xn : X n = 1) (ne : L (P 2-P 0) ≠ 0)
    (eq2 : h 2 - h 0 = c * L (P 2-P 0)) (eq3 : h 3 - h 0 = 1+c*L (P 3-P 0)) :
    let Q := fun i => P i + h i • n
    Submodule.span ℝ {M-Q 0,Q 2-Q 0,Q 3-Q 0} = ⊤ := by
  intro Q
  let K := L - L n • X
  let F := X - c • K
  have qh (i) : H (Q i) = d := by simp [Q,plane,hn]
  have qx (i) : X (Q i-Q 0) = h i - h 0 := by simp [Q,line,xn]
  have qk (i) : K (Q i-Q 0) = L (P i-P 0) := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,qx,smul_eq_mul]
    simp only [Q,map_sub,map_add,map_smul,smul_eq_mul]
    ring
  have qf (i) : F (Q i-Q 0) = h i - h 0 - c * L (P i-P 0) := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,qx,qk,smul_eq_mul]
  have nz : Q 2-Q 0 ≠ 0 := fun eq => ne (by rw [← qk,eq,map_zero])
  have sep : Q 3-Q 0 ∉ Submodule.span ℝ {Q 2-Q 0} :=
    Arc.off_span F (by rw [qf,eq2,sub_self]) (by simp [qf,eq3])
  refine Arc.span_with_normal (H := H) (n := M-Q 0)
    (by rw [map_sub,qh]; exact sub_ne_zero.mpr off) (by simp [qh]) (by simp [qh])
    nz sep ?_ ?_ ?_ <;> exact Submodule.subset_span (by simp)

end Tame.Triangle
end

/-! ## MarkerOpen -/
section

/-!
# Openness of the strict pentagon conditions inside a plane

Use one fixed point M off the plane to coordinatize nearby pentagons.
Strict inequalities persist by continuity. For five points still in the
plane the coefficient at M vanishes, so the two new rows remain planar.
-/

namespace Tame.Triangle
open Filter Topology

private theorem coeff_on_plane {E M F G X : Space} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (sp : Submodule.span ℝ {M-E,F-E,G-E} = ⊤) (hm : H M ≠ s)
    (he : H E = s) (hf : H F = s) (hg : H G = s) (hx : H X = s) :
    (coeff E M F G X).1 = 0 := by
  have val := value_of_point (A := E) (U := M) (W := F) (Z := G)
    H s (coeff_normal E M F G X)
  rw [point_coeff sp,he,hf,hg,hx,sub_self,mul_zero,mul_zero,mul_zero,
    add_zero,add_zero,sub_zero] at val
  exact neg_eq_zero.mp ((mul_eq_zero.mp val.symm).resolve_right (sub_ne_zero.mpr hm))

def NarrowAt (P : Fin 5 → Space) (M : Space) (B : ℝ) : Prop :=
  Narrow (P 0) (P 1) (P 2) (P 3) (P 4) B ∧ Submodule.span ℝ {M-P 0,P 2-P 0,P 3-P 0} = ⊤

variable {B : ℝ}

theorem NarrowAt.open_in_plane {P : Fin 5 → Space} {M : Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : NarrowAt P M B) (off : H M ≠ d) :
    ∀ᶠ Q in 𝓝 P, (∀ i, H (Q i)=d) → NarrowAt Q M B := by
  obtain ⟨⟨mk,bound⟩,sp⟩ := h
  let valid := {p : Coeff × Coeff | markerCore p.1 p.2 ∧
    p.1.2.1*p.2.2.2.1-p.1.2.2.1*p.2.2.1 < B*p.2.2.1}
  have op : IsOpen valid := by
    simp only [valid,Set.ofPred_and]
    exact core_open.inter (isOpen_lt (by fun_prop) (by fun_prop))
  have init : (coeff (P 0) M (P 2) (P 3) (P 1),coeff (P 0) M (P 2) (P 3) (P 4)) ∈ valid := by
    obtain ⟨eqv,eqd⟩ := mk.nominal sp
    rw [eqv,eqd]
    exact ⟨mk.core,bound⟩
  have c (i : Fin 5) := (continuous_apply i).tendsto P
  filter_upwards [eventually_rows sp (c 0) tendsto_const_nhds (c 1) (c 2) (c 3) (c 4)
    (op.eventually_mem init)] with Q hp plane
  obtain ⟨sp',core,small⟩ := hp
  have in_plane (i) := coeff_on_plane sp' off (plane 0) (plane 2) (plane 3) (plane i)
  exact ⟨⟨⟨_,_,core,coeff_normal _ _ _ _ _,coeff_normal _ _ _ _ _,in_plane 1,in_plane 4,
    (point_base (in_plane 1) M).trans (point_coeff sp'),
    (point_base (in_plane 4) M).trans (point_coeff sp')⟩,small⟩,sp'⟩

end Tame.Triangle
end

/-! ## MarkerRatio -/
section

/-!
# Quantitative planar markers

For a linear functional X vanishing on T-E, the transverse distances
at G and Q are fixed multiples of the distance at F. The numerators
are the second entry in the tip row and the first adjacent minor.
-/
namespace Tame.Triangle
variable {E Q F G T : Space} {X : Space →ₗ[ℝ] ℝ} {B : ℝ}

theorem Marker.transverse (m : Marker E Q F G T) (xt : X (T-E) = 0) :
    m.d.2.1 * X (G-E) = -(m.d.2.2.1 * X (F-E)) ∧
    m.d.2.1 * X (Q-E) = -((m.v.2.1*m.d.2.2.1 - m.v.2.2.1*m.d.2.1) * X (F-E)) := by
  have row {r : Coeff} (n : Normal r) : X (point E E F G r - E) =
      r.2.1 * X (G-E) + r.2.2.1 * X (F-E) := by
    rw [point_sub _ _ _ _ n,sub_self,smul_zero,zero_add,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,add_comm]
  have tip := row m.nd
  rw [m.ed,xt] at tip
  refine ⟨eq_neg_of_add_eq_zero_left tip.symm,?_⟩
  have red := row m.nv
  rw [m.ev] at red
  rw [red]
  linear_combination -m.v.2.1 * tip

theorem Marker.exists_bound (m : Marker E Q F G T) :
    ∃ B : ℝ, m.v.2.1*m.d.2.2.1 - m.v.2.2.1*m.d.2.1 < B*m.d.2.1 := by
  obtain ⟨B,lt⟩ := exists_gt ((m.v.2.1*m.d.2.2.1 - m.v.2.2.1*m.d.2.1)/m.d.2.1)
  exact ⟨B,(div_lt_iff₀ m.core.2.1.1).mp lt⟩

end Tame.Triangle
end

/-! ## MarkerRatioLift -/
section

/-!
# Lifting a marker with two prescribed fixed vertices

Start the lift by giving G height one, E and F height zero. The marker
equations then prescribe the heights of T and Q. Subtracting an affine
function of the station preserves both equations, and lets any two
distinct stations stay at height zero.
-/
namespace Tame.Triangle

private theorem point_affine {r : Coeff} (hn : Normal r)
    (A : Space →ᵃ[ℝ] Space) (E F G : Space) :
    point (A E) (A E) (A F) (A G) r = A (point E E F G r) := by
  have sub (x : Space) : A x - A E = A.linear (x-E) := (A.linear_apply_vsub x E).symm
  have eq := point_sub (A E) (A E) (A F) (A G) hn
  exact sub_left_inj.mp (eq.trans (by
    rw [sub,sub,sub,sub,point_sub _ _ _ _ hn,map_add,map_add,map_smul,map_smul,map_smul]))

theorem Narrow.affine {B : ℝ} {E Q F G T : Space} (h : Narrow E Q F G T B)
    (A : Space →ᵃ[ℝ] Space) :
    Narrow (A E) (A Q) (A F) (A G) (A T) B := by
  obtain ⟨m,bound⟩ := h
  exact ⟨⟨m.v,m.d,m.core,m.nv,m.nd,m.zv,m.zd,
    (point_affine m.nv A E F G).trans (congrArg A m.ev),
    (point_affine m.nd A E F G).trans (congrArg A m.ed)⟩,bound⟩

theorem lift_narrow {B : ℝ} (P : Fin 5 → Space)
    {H L X : Space →ₗ[ℝ] ℝ} {M n : Space} {a d : ℝ} {i j : Fin 5}
    (pen : Narrow (P 0) (P 1) (P 2) (P 3) (P 4) B)
    (plane : ∀ b, H (P b) = d) (line : ∀ b, X (P b) = a)
    (off : H M ≠ d) (hn : H n = 0) (xn : X n = 1) (sep : L (P 2 - P 0) ≠ 0)
    (ne : L (P i) ≠ L (P j)) :
    ∃ h : Fin 5 → ℝ, h i = 0 ∧ h j = 0 ∧ NarrowAt (fun k => P k + h k • n) M B := by
  obtain ⟨mk,bound⟩ := pen
  let heights : Fin 5 → ℝ := ![0, mk.v.2.1, 0, 1, mk.d.2.1]
  let c := (heights i - heights j) / (L (P j) - L (P i))
  let h := fun k => heights k - heights i + c * (L (P k) - L (P i))
  have hi : h i = 0 := by simp [h]
  have hj : h j = 0 := by
    dsimp only [h, c]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
    ring
  refine ⟨h,hi,hj,?_,lateral_span (h := h) plane line off hn xn sep (c := c) ?_ ?_⟩
  case refine_2 => simp [h,heights]; ring
  case refine_3 => simp [h,heights]; ring
  let A : Space →ᵃ[ℝ] Space := (LinearMap.id + c • L.smulRight n).toAffineMap -
    AffineMap.const ℝ Space ((heights i + c * L (P i)) • n)
  have step (k) : P k + h k • n = A (P k) + heights k • n := by
    change _ = P k + c • (L (P k) • n) - (heights i + c * L (P i)) • n + heights k • n
    unfold h
    generalize c = r
    module
  simp only [step]
  have raise (r : Coeff) (hr : Normal r) :
      point (A (P 0)) (A (P 0)) (A (P 2)) (A (P 3) + n) r =
        A (point (P 0) (P 0) (P 2) (P 3) r) + r.2.1 • n := by
    rw [← point_affine hr]
    simp only [point,smul_add]
    abel
  refine ⟨⟨mk.v,mk.d,mk.core,mk.nv,mk.nd,mk.zv,mk.zd,?_,?_⟩,bound⟩
  · simpa [heights,mk.ev] using raise _ mk.nv
  simpa [heights,mk.ed] using raise _ mk.nd

end Tame.Triangle
end

/-! ## MarkerRatioLine -/
section

/-!
# Recovering a strict pentagon from a line

A five-tuple can obey the two strict affine equations while all five
points are collinear. Lift it inside its plane, leaving two prescribed
vertices in place. A third position chooses the sign of a common
transverse scale. The last two positions can realize either sign.
Undoing the scale gives an actual noncollinear pentagon on the curve.
-/
namespace Tame.Triangle
open Realization
noncomputable section

variable {B : ℝ}

/-- Undoing the transverse scale preserves the spanning frame. -/
private theorem span_undo_full {E F G M : Space} {X H : Space →ₗ[ℝ] ℝ} {a r d : ℝ} {n : Space}
    (hn : H n = 0) (he : H E=d) (hf : H F=d) (hg : H G=d) (hm : H M≠d)
    (base : Submodule.span ℝ {M-Realization.scale X a n r E,
      Realization.scale X a n r F - Realization.scale X a n r E,
      Realization.scale X a n r G - Realization.scale X a n r E} = ⊤)
    (pr : r ≠ 0) (xn : X n=1) :
    Submodule.span ℝ {M-E,F-E,G-E} = ⊤ := by
  let A := Realization.dilation X a n xn r pr
  have height (x : Space) : H (A x) = H x := by
    change H (x + ((r-1)*(X x-a)) • n) = H x
    rw [map_add,map_smul,hn,smul_zero,add_zero]
  have full : Submodule.span ℝ {A M-A E,A F-A E,A G-A E} = ⊤ :=
    frame_of_height (E := A E) (F := A F) (G := A G) (n := M-A E) base
      ((height E).trans he) ((height F).trans hf) ((height G).trans hg) (by rw [height]; exact hm)
  have sub (x : Space) : A.linear (x-E) = A x - A E := A.toAffineMap.linear_apply_vsub x E
  apply (Submodule.map_eq_top_iff (e := A.linear)).mp
  rw [Submodule.map_span]
  simpa only [Set.image_insert_eq, Set.image_singleton, LinearEquiv.coe_coe,sub] using full

theorem NarrowAt.undo {P : Fin 5 → Space} {M : Space} {H X : Space →ₗ[ℝ] ℝ}
    {d a r : ℝ} {n : Space}
    (h : (∀ i, H (scale X a n r⁻¹ (P i)) = d) → NarrowAt (fun i => scale X a n r⁻¹ (P i)) M B)
    (plane : ∀ i, H (P i) = d) (off : H M ≠ d) (hn : H n = 0)
    (xn : X n = 1) (pr : r ≠ 0) : NarrowAt P M B := by
  obtain ⟨mk,sp⟩ := h fun i => by
    change H (P i + ((r⁻¹-1)*(X (P i)-a)) • n) = d
    simp [hn,plane]
  refine ⟨?_,span_undo_full hn (plane 0) (plane 2) (plane 3) off sp (inv_ne_zero pr) xn⟩
  let A := dilation X a n xn r⁻¹ (inv_ne_zero pr)
  have undo (x : Space) : A.symm.toAffineMap (scale X a n r⁻¹ x) = x := A.symm_apply_apply _
  simpa only [undo] using mk.affine A.symm.toAffineMap

end
end Tame.Triangle
end

/-! ## PlanarPentagon -/
section

/-! # Pentagon strictness after forgetting the coefficient bound -/
namespace Tame.Triangle
open Set Filter Topology Realization
noncomputable section

def Pentagon (P : Fin 5 → Space) : Prop :=
  Nonempty (Marker (P 0) (P 1) (P 2) (P 3) (P 4))

def StrictAt (P : Fin 5 → Space) (M : Space) : Prop :=
  Pentagon P ∧ Submodule.span ℝ {M-P 0,P 2-P 0,P 3-P 0} = ⊤

theorem NarrowAt.strict {P : Fin 5 → Space} {M : Space} {B : ℝ} (h : NarrowAt P M B) : StrictAt P M :=
  ⟨⟨h.1.choose⟩,h.2⟩

theorem StrictAt.open_in_plane {P : Fin 5 → Space} {M : Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : StrictAt P M) (off : H M ≠ d) :
    ∀ᶠ Q in 𝓝 P, (∀ i, H (Q i)=d) → StrictAt Q M := by
  obtain ⟨⟨mk⟩,sp⟩ := h
  obtain ⟨B,bound⟩ := mk.exists_bound
  have narrow : NarrowAt P M B := ⟨⟨mk,bound⟩,sp⟩
  exact (narrow.open_in_plane off).mono fun _ ok plane => (ok plane).strict

end
end Tame.Triangle
end

/-! ## Tame.FiveContacts -/
section

/-!
# Interchanging the two middle vertices

Express U in the frame determined by A, V, W and Z. The three minors
among Z, W and A are divided by the original positive U coefficient.
The minors paired with the new second column become the respective
D coefficients divided by the same positive scalar.
-/

namespace Tame.Triangle
noncomputable section

def swapV (v : Coeff) : Coeff :=
  (1/v.1,v.2.1/v.1,v.2.2.1/v.1,v.2.2.2/v.1)

def swapD (v d : Coeff) : Coeff :=
  (-d.1/v.1,d.2.1-d.1*v.2.1/v.1,d.2.2.1-d.1*v.2.2.1/v.1,d.2.2.2-d.1*v.2.2.2/v.1)

theorem swap_order {v d : Coeff} (core : markerCore v d) (u : 0 < v.1) (dn : d.1 < 0) :
    Model.Ordered (cols (swapV v) (swapD v d)) := by
  obtain ⟨hv,hd,zw,wa⟩ := core
  have pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < y-d.1*x/v.1 :=
    sub_pos.mpr ((div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos dn hx) u).trans hy)
  have inner {x y X Y : ℝ} (h : x*Y > X*y) :
      x/v.1 * (Y-d.1*X/v.1) > X/v.1 * (y-d.1*x/v.1) := by
    apply sub_pos.mp
    convert div_pos (sub_pos.mpr h) u using 1
    ring
  have outer {y : ℝ} (hy : 0 < y) (x : ℝ) :
      1/v.1 * (y-d.1*x/v.1) > -d.1/v.1 * (x/v.1) := by
    apply sub_pos.mp
    convert div_pos hy u using 1
    ring
  exact direct_order
    ⟨⟨⟨div_pos hv.1 u, div_pos hv.2.1 u, div_pos hv.2.2 u⟩,
      ⟨pos hv.1 hd.1, pos hv.2.1 hd.2.1, pos hv.2.2 hd.2.2⟩, inner zw, inner wa⟩,
      one_div_pos.mpr u, outer hd.1 _⟩ (div_pos (neg_pos.mpr dn) u)

end
end Tame.Triangle

/-!
# A frame with the two middle vertices exchanged

If Q has nonzero signed coefficient at M, the equation for Q can
be solved for M. Substitution in the equation for T' produces the
second row of the exchanged frame.
-/

namespace Tame.Triangle
noncomputable section
variable {v d : Coeff} {E M Q F G' T' : Space}

theorem normal_swapV (hv : Normal v) (hu : v.1 ≠ 0) : Normal (swapV v) := by
  unfold Normal at hv
  simp only [Normal, swapV]
  calc
    _ = (-1 + v.2.1 + v.2.2.1 - v.2.2.2) / v.1 := by ring
    _ = 1 := (div_eq_one_iff_eq hu).mpr (by linarith)

theorem normal_swapD (hv : Normal v) (hd : Normal d) (hu : v.1 ≠ 0) :
    Normal (swapD v d) := by
  have h := normal_swapV hv hu
  simp only [Normal, swapV, swapD] at h hd ⊢
  calc
    _ = d.2.1 + d.2.2.1 - d.2.2.2 -
        d.1 * (-(1/v.1) + v.2.1/v.1 + v.2.2.1/v.1 - v.2.2.2/v.1) := by ring
    _ = 1 := by rw [h]; linarith

theorem point_swapV (hq : Q = point E M F G' v) (hu : v.1 ≠ 0) :
    point E Q F G' (swapV v) = M := by
  rw [hq]
  calc
    _ = (1/v.1 * v.1) • M := by simp only [point, swapV]; module
    _ = M := by rw [div_mul_cancel₀ _ hu, one_smul]

theorem point_swapD (hq : Q = point E M F G' v) (ht : T' = point E M F G' d)
    (hu : v.1 ≠ 0) : point E Q F G' (swapD v d) = T' := by
  rw [hq, ht]
  calc
    _ = (-d.1/v.1 * v.1) • M + d.2.1 • G' + d.2.2.1 • F - d.2.2.2 • E := by
      simp only [point, swapD]
      module
    _ = _ := by rw [div_mul_cancel₀ _ hu]; rfl

theorem swap_span (span : Submodule.span ℝ {M-E,F-E,G'-E} = ⊤)
    (hq : Q = point E M F G' v) (hv : Normal v) (hu : v.1 ≠ 0) :
    Submodule.span ℝ {Q-E,F-E,G'-E} = ⊤ := by
  let S := Submodule.span ℝ {Q-E,F-E,G'-E}
  have q : Q-E ∈ S := Submodule.subset_span (by simp)
  have f : F-E ∈ S := Submodule.subset_span (by simp)
  have g : G'-E ∈ S := Submodule.subset_span (by simp)
  have m : M-E ∈ S := by
    apply (S.smul_mem_iff (neg_ne_zero.mpr hu)).mp
    have eq : (-v.1) • (M-E) = Q-E - v.2.1 • (G'-E) - v.2.2.1 • (F-E) := by
      have ha : v.2.2.2 = -v.1 + v.2.1 + v.2.2.1 - 1 := by
        unfold Normal at hv
        linarith
      rw [hq,point,ha]
      module
    rw [eq]
    exact S.sub_mem (S.sub_mem q (S.smul_mem _ g)) (S.smul_mem _ f)
  apply top_unique
  rw [← span]
  exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨m,Set.insert_subset_iff.mpr
    ⟨f,Set.singleton_subset_iff.mpr g⟩⟩)

/-- The original frame and the ordered columns in the exchanged frame
certify a trefoil with Q preceding M. -/
theorem swap_trefoil (span : Submodule.span ℝ {M-E,F-E,G'-E} = ⊤)
    (hq : Q = point E M F G' v) (ht : T' = point E M F G' d)
    (hv : Normal v) (hd : Normal d) (hu : v.1 ≠ 0)
    (ord : Model.Ordered (cols (swapV v) (swapD v d))) :
    Minor.Certified ![E,Q,M,F,G',T'] :=
  coefficient_certificate (swap_span span hq hv hu)
    (normal_swapV hv hu) (normal_swapD hv hd hu) ord
    (point_swapV hq hu).symm (point_swapD hq ht hu).symm

end
end Tame.Triangle

/-!
# Choosing the two height ratios for a fixed marker

Only the first coordinates of the two coefficient rows vanish in the
limit. Their relative signs are controlled by the height ratio b, which
can be chosen on either side of z according to the order of the vertices.
-/

namespace Tame.Triangle
open Filter Topology

end Tame.Triangle

/-!
# Moving the final pair of vertices at a prescribed height ratio
-/
namespace Tame.Realization
open Set Filter Topology
noncomputable section

end
end Tame.Realization

/-!
# Realizing two opposite lifts of the same planar point

Choose both signs at the repeated parameter before deciding their order.
The two possible resolutions at the other moving vertex are sampled at
the same scale, so either order of the repeated pair suffices.
-/
namespace Tame.Realization
open Set Filter Topology
noncomputable section

end
end Tame.Realization

/-!
# Splitting the interior contact

The construction works in either normal direction. Whichever order the
two opposite departures at Q have on the curve, F can move to the side
that resolves the crossing.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

end
end Tame.Triangle

/-!
# A marker off the plane

Use the height of M as the unit, with either sign. Give G and T small
heights r and br in these units. The two cases use b = z/2 and b = 2z,
so no search for a configuration with equal crossing heights is necessary.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

end
end Tame.Triangle
end

/-! ## MarkerSigns -/
section

/-!
# One-sided partners for a planar marker

A single accessible side lets us perturb a balanced set of rates.
No isolation or transversality at a level contact is required.
-/
namespace Tame.Triangle
open Filter Topology

def Partner (b : Bool) (h : ℝ → ℝ) (d e f g t : ℝ) : Prop :=
  if b then
    (∃ᶠ x in 𝓝 e, h x < d) ∨ (∃ᶠ x in 𝓝 f, d < h x) ∨
    (∃ᶠ x in 𝓝 g, d < h x) ∨ (∃ᶠ x in 𝓝 t, h x < d)
  else
    (∃ᶠ x in 𝓝 e, d < h x) ∨ (∃ᶠ x in 𝓝 f, h x < d) ∨
    (∃ᶠ x in 𝓝 g, h x < d) ∨ (∃ᶠ x in 𝓝 t, d < h x)

/-- A rate can be sampled on its prescribed side of the level. -/
def Available (h : ℝ → ℝ) (d i e : ℝ) : Prop :=
  e ≠ 0 → ∃ᶠ x in 𝓝 i, 0 < (h x-d)*e

namespace Available
variable {h : ℝ → ℝ} {d i e f r : ℝ}

theorem stay (i : ℝ) : Available h d i 0 := fun ne => (ne rfl).elim

theorem up (freq : ∃ᶠ x in 𝓝 i, d < h x) (pos : 0 < e) : Available h d i e :=
  fun _ => freq.mono fun _ hx => mul_pos (sub_pos.mpr hx) pos

theorem down (freq : ∃ᶠ x in 𝓝 i, h x < d) : Available h d i (-1) :=
  fun _ => freq.mono fun _ hx =>
    mul_pos_of_neg_of_neg (sub_neg.mpr hx) (neg_lt_zero.mpr zero_lt_one)

/-- A nonzero sum has the sign of one of its summands. -/
theorem perturb (a : Available h d i e) (b : Available h d i f) (hr : 0 < r) :
    Available h d i (e + f*r) := by
  intro ne
  have same {x : ℝ} (ok : Available h d i x) (hx : 0 < (e+f*r)*x) :
      ∃ᶠ y in 𝓝 i, 0 < (h y-d)*(e+f*r) := by
    apply (ok (right_ne_zero_of_mul hx.ne')).mono
    intro y hy
    apply pos_of_mul_pos_left _ (sq_nonneg x)
    convert mul_pos hy hx using 1
    ring
  by_cases pos : 0 < (e+f*r)*e
  · exact same a pos
  apply same b
  apply pos_of_mul_pos_left _ hr.le
  rw [mul_assoc]
  have sq := mul_self_pos.mpr ne
  rw [mul_add] at sq
  exact sq.trans_le (add_le_of_nonpos_left (le_of_not_gt pos))

end Available
end Tame.Triangle
end

/-! ## MarkerRates -/
section

/-!
# Moving a balanced configuration to the required side

One available contact changes the second height at nonzero speed.
The first height and the first adjacent minor stay positive by openness.
This works both for a lowered Q and for two balanced partners.
-/

namespace Tame.Triangle
open Filter Topology Available
noncomputable section

def rate (e f g : ℝ) (v : Coeff) := v.2.1*g + v.2.2.1*f - v.2.2.2*e

private theorem Partner.direction {h : ℝ → ℝ} {s i j k t : ℝ} {b : Bool}
    {d : Coeff} (p : Partner b h s i j k t) (pos : tailPos d) :
    ∃ E F G T : ℝ, Available h s i E ∧ Available h s j F ∧ Available h s k G ∧
      Available h s t T ∧ (if b then 0 < rate E F G d - T else rate E F G d - T < 0) := by
  obtain ⟨dz,dw,da⟩ := pos
  cases b <;> simp only [Partner,Bool.false_eq_true,ite_false,ite_true] at p ⊢
  · rcases p with pe | pf | pg | pt
    · exact ⟨1,0,0,0,up pe zero_lt_one,stay j,stay k,stay t,by simp [rate,da]⟩
    · exact ⟨0,-1,0,0,stay i,down pf,stay k,stay t,by simp [rate,dw]⟩
    · exact ⟨0,0,-1,0,stay i,stay j,down pg,stay t,by simp [rate,dz]⟩
    · exact ⟨0,0,0,1,stay i,stay j,stay k,up pt zero_lt_one,by simp [rate]⟩
  · rcases p with ne | pf | pg | nt
    · exact ⟨-1,0,0,0,down ne,stay j,stay k,stay t,by simp [rate,da]⟩
    · exact ⟨0,1,0,0,stay i,up pf zero_lt_one,stay k,stay t,by simp [rate,dw]⟩
    · exact ⟨0,0,1,0,stay i,stay j,up pg zero_lt_one,stay t,by simp [rate,dz]⟩
    · exact ⟨0,0,0,-1,stay i,stay j,stay k,down nt,by simp [rate]⟩

def strictRates (v d : Coeff) (x y : ℝ) : Prop :=
  0 < x ∧ x*d.2.1 > y*v.2.1

private theorem strict_open :
    IsOpen {p : ℝ × ℝ × Coeff × Coeff | strictRates p.2.2.1 p.2.2.2 p.1 p.2.1} := by
  simp only [strictRates, gt_iff_lt, Set.ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop

theorem rates_near {h : ℝ → ℝ} {s i j k t : ℝ} {b : Bool} {v d : Coeff} {e f g u q : ℝ}
    (p : Partner b h s i j k t) (core : markerCore v d)
    (ae : Available h s i e) (af : Available h s j f)
    (ag : Available h s k g) (au : Available h s t u)
    (zero : rate e f g d = u) (good : 0 < rate e f g v - q) :
    ∃ E F G T : ℝ, Available h s i E ∧ Available h s j F ∧ Available h s k G ∧
      Available h s t T ∧ ∀ᶠ c : Coeff × Coeff in 𝓝 (v,d), ∀ ε : ℝ, 0 < ε →
        c.1.1 = ε * (rate E F G c.1 - q) → c.2.1 = ε * (rate E F G c.2 - T) →
        0 < c.1.1 ∧ (if b then Model.Ordered (cols c.1 c.2)
          else Model.Ordered (cols (swapV c.1) (swapD c.1 c.2))) := by
  obtain ⟨E,F,G,U,be,bf,bg,bu,dir⟩ := p.direction core.2.1
  let x (r : ℝ) (v : Coeff) := rate (e+E*r) (f+F*r) (g+G*r) v
  have init : strictRates v d (x 0 v - q) (x 0 d - (u+U*0)) := by
    simp only [x,mul_zero,add_zero,zero,sub_self]
    exact ⟨good,by simpa using mul_pos good core.2.1.1⟩
  have c : Continuous (fun r => (x r v - q,x r d - (u+U*r),v,d)) := by
    unfold x rate
    fun_prop
  have sep : ∀ᶠ r in 𝓝 (0:ℝ), strictRates v d (x r v - q) (x r d - (u+U*r)) :=
    c.continuousAt (strict_open.mem_nhds init)
  obtain ⟨r,strict,hr⟩ :=
    ((sep.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  change 0 < r at hr
  refine ⟨_,_,_,_,ae.perturb be hr,af.perturb bf hr,ag.perturb bg hr,au.perturb bu hr,?_⟩
  have side : if b then 0 < x r d - (u+U*r) else x r d - (u+U*r) < 0 := by
    rw [show x r d - (u+U*r) = (rate E F G d - U)*r by
      rw [← zero]; unfold x rate; ring]
    cases b
    · exact mul_neg_of_neg_of_pos dir hr
    · exact mul_pos dir hr
  have c' : Continuous (fun p : Coeff × Coeff => (x r p.1 - q,x r p.2 - (u+U*r),p)) := by
    unfold x rate
    fun_prop
  have sc : ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d),
      strictRates p.1 p.2 (x r p.1 - q) (x r p.2 - (u+U*r)) :=
    c'.continuousAt (strict_open.mem_nhds strict)
  have ss : ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d),
      if b then 0 < x r p.2 - (u+U*r) else x r p.2 - (u+U*r) < 0 := by
    cases b
    · exact c'.snd.fst.continuousAt.eventually_lt_const side
    · exact c'.snd.fst.continuousAt.eventually_const_lt side
  have co : ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d), markerCore p.1 p.2 := core_open.mem_nhds core
  filter_upwards [sc,ss,co] with p hp direction ok ε he eqv eqd
  have pv : 0 < p.1.1 := by rw [eqv]; exact mul_pos he hp.1
  refine ⟨pv,?_⟩
  cases b
  · exact swap_order ok pv (by rw [eqd]; exact mul_neg_of_pos_of_neg he direction)
  · apply direct_order _ (by rw [eqd]; exact mul_pos he direction)
    refine ⟨ok,pv,?_⟩
    rw [eqv,eqd,mul_assoc,mul_assoc]
    exact mul_lt_mul_of_pos_left hp.2 he

end
end Tame.Triangle
end

/-! ## MarkerBalance -/
section

/-!
# Balancing two prescribed height signs

For each available pair, choose heights that preserve the crossing at
first order and place the marker strictly below the lifted plane. All
other heights can be zero.
-/
namespace Tame.Triangle
open Filter Topology

def Paired (h : ℝ → ℝ) (d e f g t : ℝ) : Prop :=
  (((∃ᶠ x in 𝓝 f, d < h x) ∨ (∃ᶠ x in 𝓝 g, d < h x)) ∧
    ((∃ᶠ x in 𝓝 e, d < h x) ∨ (∃ᶠ x in 𝓝 t, d < h x))) ∨
  ((∃ᶠ x in 𝓝 e, h x < d) ∧ (∃ᶠ x in 𝓝 t, d < h x))

theorem Paired.partner {h : ℝ → ℝ} {d e f g t : ℝ} (p : Paired h d e f g t)
    (b : Bool) : Partner b h d e f g t := by
  cases b
  · rcases p with ⟨_,pe|pt⟩ | ⟨_,pt⟩
    · exact Or.inl pe
    all_goals exact Or.inr (Or.inr (Or.inr pt))
  · rcases p with ⟨pf|pg,_⟩ | ⟨ne,_⟩
    · exact Or.inr (Or.inl pf)
    · exact Or.inr (Or.inr (Or.inl pg))
    · exact Or.inl ne

open Available in
theorem Paired.balance {h : ℝ → ℝ} {d e f g t : ℝ} (p : Paired h d e f g t)
    {v u : Coeff} (core : markerCore v u) :
    ∃ E F G T : ℝ,
      Available h d e E ∧ Available h d f F ∧ Available h d g G ∧ Available h d t T ∧
      rate E F G u = T ∧ 0 < rate E F G v := by
  obtain ⟨⟨r,s,c⟩,⟨z,w,a⟩,zw,wa⟩ := core
  rcases p with ⟨pf | pg,pe | pt⟩ | ⟨ne,pt⟩
  · refine ⟨_,_,0,0,up pe w,up pf a,stay g,stay t,?_,?_⟩
    · simp [rate,mul_comm]
    simpa only [rate,mul_zero,zero_add,sub_pos] using wa
  · exact ⟨0,1,0,_,stay e,up pf zero_lt_one,stay g,up pt w,
      by simp [rate],by simpa [rate] using s⟩
  · refine ⟨_,0,_,0,up pe z,stay f,up pg a,stay t,?_,?_⟩
    · simp [rate,mul_comm]
    simp only [rate,mul_zero,add_zero,sub_pos]
    apply (mul_lt_mul_iff_right₀ w).mp
    linarith only [mul_lt_mul_of_pos_right wa z,mul_lt_mul_of_pos_right zw a]
  · exact ⟨0,0,1,_,stay e,stay f,up pg zero_lt_one,up pt z,
      by simp [rate],by simpa [rate] using r⟩
  exact ⟨-1,0,0,_,down ne,stay f,stay g,up pt a,by simp [rate],by simpa [rate] using c⟩

end Tame.Triangle
end

/-! ## MarkerPair -/
section

/-!
# Both marker tests from one balance

Hold M fixed and sample the five contacts at one common positive scale.
Q can have a negative rate of its own, or two partners can give the
initial balance with Q stationary. The order selects the sign needed at T.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

private theorem first_rate {E M F G Q : Space} {H : Space →ₗ[ℝ] ℝ}
    {s e f g q r : ℝ} {v : Coeff}
    (ev : point E M F G v = Q) (nv : Normal v)
    (hm : s < H M) (he : H E - s = r*e) (hf : H F - s = r*f)
    (hg : H G - s = r*g) (hq : H Q - s = r*q) :
    v.1 = r/(H M-s) * (rate e f g v - q) := by
  have h := value_of_point (A := E) (U := M) (W := F) (Z := G) H s nv
  rw [ev,he,hf,hg,hq] at h
  rw [div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr hm).ne']
  unfold rate
  linear_combination h

def TestSigns (b : Bool) (h : ℝ → ℝ) (d : ℝ) (p : Fin 5 → ℝ) : Prop :=
  ((∃ᶠ s in 𝓝 (p 1), h s < d) ∧ Partner b h d (p 0) (p 2) (p 3) (p 4)) ∨
  Paired h d (p 0) (p 2) (p 3) (p 4)

theorem StrictAt.trefoil {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d m : ℝ} {p : Fin 5 → ℝ} {b : Bool}
    (pent : StrictAt (K.curve ∘ p) (K.curve m)) (ord : Inserted b m p)
    (plane : ∀ i, H (K.curve (p i)) = d) (above : d < H (K.curve m))
    (signs : TestSigns b (H ∘ K.curve) d p) : Minor.HasCertificate K := by
  obtain ⟨⟨mk⟩,span⟩ := pent
  let A (i : Fin 5) := Available (H ∘ K.curve) d (p i)
  obtain ⟨E,F,G,T,Q,aE,aF,aG,aT,aQ,zero,good,partner⟩ :
      ∃ E F G T Q, A 0 E ∧ A 2 F ∧ A 3 G ∧ A 4 T ∧ A 1 Q ∧
        rate E F G mk.d = T ∧
        0 < rate E F G mk.v - Q ∧
        Partner b (H ∘ K.curve) d (p 0) (p 2) (p 3) (p 4) := by
    rcases signs with ⟨nq,partner⟩ | pair
    · exact ⟨0,0,0,0,-1,Available.stay _,Available.stay _,Available.stay _,Available.stay _,
        Available.down nq,by simp [rate],by simp [rate],partner⟩
    obtain ⟨e,f,g,t,ae,af,ag,at',zero,good⟩ := pair.balance mk.core
    exact ⟨e,f,g,t,0,ae,af,ag,at',Available.stay _,zero,by rw [sub_zero]; exact good,pair.partner b⟩
  obtain ⟨E',F',G',T',ae,af,ag,at',near⟩ := rates_near partner
    mk.core aE aF aG aT zero good
  obtain ⟨eqv,eqd⟩ := mk.nominal span
  rw [← eqv,← eqd] at near
  have c (i : Fin 5) := (K.continuous.comp (continuous_apply i)).tendsto p
  have rows := eventually_rows span (c 0) tendsto_const_nhds (c 1) (c 2) (c 3) (c 4) near
  let z : Fin 5 → ℝ := ![E',Q,F',G',T']
  have avail : ∀ i, A i (z i) := by
    intro i
    fin_cases i
    · exact ae
    · exact aQ
    · exact af
    · exact ag
    · exact at'
  have cd : Continuous (fun u => H (K.curve u) - d) :=
    (H.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const
  obtain ⟨r,hr,u,⟨order,sp,ok⟩,eq⟩ := Realization.realize_near (z := z) cd
    (fun i => sub_eq_zero.mpr (plane i)) avail (ord.stable.and rows)
  have nv := coeff_normal (K.curve (u 0)) (K.curve m) (K.curve (u 2)) (K.curve (u 3)) (K.curve (u 1))
  have nd := coeff_normal (K.curve (u 0)) (K.curve m) (K.curve (u 2)) (K.curve (u 3)) (K.curve (u 4))
  have ev := first_rate (point_coeff sp) nv above (eq 0) (eq 2) (eq 3) (eq 1)
  have ed := first_rate (point_coeff sp) nd above (eq 0) (eq 2) (eq 3) (eq 4)
  obtain ⟨pv,ord'⟩ := ok _ (div_pos hr (sub_pos.mpr above)) ev ed
  apply read_marker (K := K) order
  cases b
  · exact swap_trefoil sp (point_coeff sp).symm (point_coeff sp).symm nv nd pv.ne' ord'
  · exact coefficient_certificate sp nv nd ord' (point_coeff sp).symm (point_coeff sp).symm

end
end Tame.Triangle
end

/-! ## PentagonLate -/
section

/-!
# Keeping two moving vertices of a strict pentagon

First choose a strict pentagon in the interior of the prescribed
neighborhood. Replacing its two fixed entries by nearby planar entries
then preserves both the neighborhood and strictness. The other three
entries can remain unchanged for the entire tail.
-/
namespace Tame.Triangle
open Set Filter Topology

def Approximable (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (M : Space)
    (t : Fin 5 → ℝ) (i j : Fin 5) : Prop :=
  ∀ U ∈ 𝓝 t, ∃ v ∈ U, v i = t i ∧ v j = t j ∧
    (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M

variable {K : Knot} {p v : Fin 5 → ℝ} {i j : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d B : ℝ}
    {M : Space} {U : Set (Fin 5 → ℝ)}

theorem NarrowAt.replace_two (strict : NarrowAt (K.curve ∘ v) M B)
    (vin : v ∈ interior U) (vi : v i = p i) (vj : v j = p j)
    (plane : ∀ b, H (K.curve (v b)) = d) (off : H M ≠ d) :
    ∀ᶠ q in 𝓝 p, H (K.curve (q i)) = d → H (K.curve (q j)) = d →
      ∃ w ∈ U, w i = q i ∧ w j = q j ∧
        (∀ b, H (K.curve (w b)) = d) ∧ NarrowAt (K.curve ∘ w) M B := by
  let w := fun q : Fin 5 → ℝ => fun b => if b = i ∨ b = j then q b else v b
  have lim : Tendsto w (𝓝 p) (𝓝 v) := by
    refine tendsto_pi_nhds.mpr fun b => ?_
    by_cases h : b = i ∨ b = j
    · have eq : v b = p b := by rcases h with rfl | rfl <;> assumption
      simpa only [w, if_pos h, eq] using (continuous_apply b).tendsto p
    · simp only [w, if_neg h]
      exact tendsto_const_nhds
  have clim : Tendsto (fun q => K.curve ∘ w q) (𝓝 p) (𝓝 (K.curve ∘ v)) :=
    tendsto_pi_nhds.mpr fun b =>
      (K.continuous.tendsto (v b)).comp (tendsto_pi_nhds.mp lim b)
  filter_upwards [lim (mem_interior_iff_mem_nhds.mp vin),
    clim.eventually (strict.open_in_plane off)] with q hq good qi qj
  have on (b : Fin 5) : H (K.curve (w q b)) = d := by
    unfold w
    split
    · next h => rcases h with rfl | rfl <;> assumption
    · exact plane b
  exact ⟨w q,hq,by simp [w],by simp [w],on,good on⟩
theorem Approximable.nearby (ap : Approximable K H d M p i j)
    (off : H M ≠ d) (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, H (K.curve (q i)) = d → H (K.curve (q j)) = d →
      ∃ w ∈ U, w i = q i ∧ w j = q j ∧
        (∀ b, H (K.curve (w b)) = d) ∧ StrictAt (K.curve ∘ w) M := by
  obtain ⟨v,vin,vi,vj,plane,⟨⟨m⟩,full⟩⟩ := ap (interior U) (interior_mem_nhds.mpr hu)
  obtain ⟨R,lt⟩ := m.exists_bound
  have strict : NarrowAt (K.curve ∘ v) M R := ⟨⟨m,lt⟩,full⟩
  filter_upwards [strict.replace_two vin vi vj plane off] with q fit qi qj
  obtain ⟨w,h,wi,wj,on,good⟩ := fit qi qj
  exact ⟨w,h,wi,wj,on,good.strict⟩

theorem Approximable.late {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    {t : Fin 5 → ℝ} {i j : Fin 5} {s : ℕ → Fin 5 → ℝ}
    (ap : Approximable K H d M t i j) (conv : Tendsto s atTop (𝓝 t))
    (off : H M ≠ d) (pi : ∀ᶠ n in atTop, H (K.curve (s n i)) = d)
    (pj : ∀ᶠ n in atTop, H (K.curve (s n j)) = d) :
    ∀ U ∈ 𝓝 t, ∀ᶠ n in atTop, ∃ v ∈ U, v i = s n i ∧ v j = s n j ∧
      (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M := by
  intro U hu
  filter_upwards [pi,pj,conv.eventually (ap.nearby off U hu)] with n hi hj fit using fit hi hj

end Tame.Triangle
end

/-! ## PentagonTests -/
section

/-!
# From a limiting pentagon to six points of the knot

The two retained parameters need only approach their limiting values.
The signs are tested at the actual parameters. Neither sign needs to be
available in the limit.
-/
namespace Tame.Triangle
open Set Filter Topology
noncomputable section

/-- A successful test using only the two indicated parameters. -/
def PairSigns (b : Bool) (h : ℝ → ℝ) (d : ℝ) (i j : Fin 5) (p : Fin 5 → ℝ) : Prop :=
  ∀ v : Fin 5 → ℝ, v i = p i → v j = p j → TestSigns b h d v

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d m : ℝ} {p : Fin 5 → ℝ} {b : Bool} {i j : Fin 5}

theorem Approximable.test (ap : Approximable K H d (K.curve m) p i j)
    (ord : Inserted b m p) (above : d < H (K.curve m))
    (signs : PairSigns b (fun x => H (K.curve x)) d i j p) :
    Minor.HasCertificate K := by
  obtain ⟨v,hv,hi,hj,plane,pent⟩ := ap {v | Inserted b m v} ord.stable
  exact pent.trefoil hv plane above (signs v hi hj)

theorem Approximable.late_test (ap : Approximable K H d (K.curve m) p i j)
    (ord : Inserted b m p) (above : d < H (K.curve m))
    {s : ℕ → Fin 5 → ℝ} (conv : Tendsto s atTop (𝓝 p))
    (pi : ∀ᶠ n in atTop, H (K.curve (s n i)) = d)
    (pj : ∀ᶠ n in atTop, H (K.curve (s n j)) = d)
    (signs : ∃ᶠ n in atTop, PairSigns b (fun x => H (K.curve x)) d i j (s n)) :
    Minor.HasCertificate K := by
  have ready := ap.late conv above.ne' pi pj {v | Inserted b m v} ord.stable
  obtain ⟨n,pass,v,hv,hi,hj,plane,pent⟩ := (signs.and_eventually ready).exists
  exact pent.trefoil hv plane above (pass v hi hj)

end
end Tame.Triangle
end

end
