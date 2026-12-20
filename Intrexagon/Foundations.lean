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

@[expose] public section

/-! ## Intrexagon.PolyRules -/
section

/-! # Finite lists of affine formulas on a parametrized set
The parameter need not trace the set injectively. -/
@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric
noncomputable section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {ι κ : Type*} {U V : Set ι} {x : ι → X} {y z : ι → Y} {w : ι → Z}

def Writes (U : Set ι) (x : ι → X) (y : ι → Y) : Prop :=
  ∃ A : Set (X →ᵃ[ℝ] Y), A.Finite ∧ ∀ i ∈ U, ∃ a ∈ A, y i = a (x i)

abbrev Form (U : Set X) (f : X → Y) := Writes U id f

namespace Writes

theorem affine (U : Set ι) (x : ι → X) (a : X →ᵃ[ℝ] Y) :
    Writes U x (fun i => a (x i)) := ⟨{a},finite_singleton a,fun _ _ => ⟨a,rfl,rfl⟩⟩

theorem const (U : Set ι) (x : ι → X) (y : Y) : Writes U x (fun _ => y) :=
  affine U x (AffineMap.const ℝ _ y)

theorem ident (U : Set ι) (x : ι → X) : Writes U x x :=
  affine U x (AffineMap.id ℝ _)

theorem mono (p : Writes U x y) (s : V ⊆ U) : Writes V x y := by
  obtain ⟨A,a,b⟩ := p
  exact ⟨A,a,fun i h => b i (s h)⟩

theorem congr (p : Writes U x y) (e : EqOn y z U) : Writes U x z := by
  obtain ⟨A,a,b⟩ := p
  exact ⟨A,a,fun i h => by rw [← e h]; exact b i h⟩

theorem move (p : Writes U x y) {x' : ι → X} (e : EqOn x x' U) : Writes U x' y := by
  obtain ⟨A,a,b⟩ := p
  refine ⟨A,a,fun i h => ?_⟩
  rw [← e h]
  exact b i h

theorem reparam (p : Writes U x y) {f : κ → ι} {S : Set κ} (m : MapsTo f S U) :
    Writes S (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨A,a,b⟩ := p
  exact ⟨A,a,fun i h => b _ (m h)⟩

theorem join (p : Writes U x y) (q : Writes V x y) : Writes (U ∪ V) x y := by
  obtain ⟨A,a,b⟩ := p
  obtain ⟨B,c,d⟩ := q
  refine ⟨A ∪ B,a.union c,?_⟩
  rintro i (h|h)
  · exact (b i h).imp fun _ k => ⟨Or.inl k.1,k.2⟩
  exact (d i h).imp fun _ k => ⟨Or.inr k.1,k.2⟩

theorem either (p : Writes U x y) (q : Writes U x z) {f : ι → Y}
    (sel : ∀ i ∈ U, f i = y i ∨ f i = z i) : Writes U x f := by
  obtain ⟨A,a,b⟩ := p
  obtain ⟨B,c,d⟩ := q
  refine ⟨A ∪ B,a.union c,?_⟩
  intro i h
  rcases sel i h with e|e
  · exact (b i h).imp fun _ k => ⟨Or.inl k.1,e.trans k.2⟩
  exact (d i h).imp fun _ k => ⟨Or.inr k.1,e.trans k.2⟩

theorem trans (p : Writes U x y) (q : Writes U y w) : Writes U x w := by
  obtain ⟨A,a,b⟩ := p
  obtain ⟨B,c,d⟩ := q
  refine ⟨image2 (fun f g => g.comp f) A B,a.image2 _ c,?_⟩
  intro i h
  obtain ⟨f,t,u⟩ := b i h
  obtain ⟨g,l,r⟩ := d i h
  exact ⟨g.comp f,mem_image2.mpr ⟨f,t,g,l,rfl⟩,r.trans (congrArg g u)⟩

theorem post (p : Writes U x y) (a : Y →ᵃ[ℝ] Z) : Writes U x (fun i => a (y i)) :=
  p.trans (affine _ _ a)

theorem prod (p : Writes U x y) (q : Writes U x w) : Writes U x (fun i => (y i,w i)) := by
  obtain ⟨A,a,b⟩ := p
  obtain ⟨B,c,d⟩ := q
  refine ⟨image2 (fun f g => f.prod g) A B,a.image2 _ c,?_⟩
  intro i h
  obtain ⟨f,t,u⟩ := b i h
  obtain ⟨g,l,r⟩ := d i h
  exact ⟨f.prod g,mem_image2.mpr ⟨f,t,g,l,rfl⟩,Prod.ext u r⟩

theorem fst {t : ι → Y × Z} (p : Writes U x t) : Writes U x (fun i => (t i).1) :=
  p.post AffineMap.fst

theorem snd {t : ι → Y × Z} (p : Writes U x t) : Writes U x (fun i => (t i).2) :=
  p.post AffineMap.snd

theorem add (p : Writes U x y) (q : Writes U x z) : Writes U x (fun i => y i + z i) :=
  (p.prod q).post (AffineMap.fst + AffineMap.snd)

theorem sub (p : Writes U x y) (q : Writes U x z) : Writes U x (fun i => y i - z i) :=
  (p.prod q).post (AffineMap.fst - AffineMap.snd)

theorem smul (p : Writes U x y) (r : ℝ) : Writes U x (fun i => r • y i) :=
  p.post (r • AffineMap.id ℝ _)

theorem neg (p : Writes U x y) : Writes U x (fun i => -y i) :=
  p.post (-(AffineMap.id ℝ _))

theorem mul {g : ι → ℝ} (p : Writes U x g) (r : ℝ) : Writes U x (fun i => r * g i) :=
  p.smul r

theorem act {g : ι → ℝ} (p : Writes U x g) (v : Y) : Writes U x (fun i => g i • v) :=
  p.post (LinearMap.toSpanSingleton ℝ Y v).toAffineMap

theorem mx {g h : ι → ℝ} (p : Writes U x g) (q : Writes U x h) :
    Writes U x (fun i => max (g i) (h i)) := p.either q fun _ _ => max_choice _ _

theorem mn {g h : ι → ℝ} (p : Writes U x g) (q : Writes U x h) :
    Writes U x (fun i => min (g i) (h i)) := p.either q fun _ _ => min_choice _ _

theorem abs {g : ι → ℝ} (p : Writes U x g) : Writes U x (fun i => |g i|) :=
  p.either p.neg fun i _ => abs_choice _

theorem norm2 {g : ι → ℝ × ℝ} (p : Writes U x g) : Writes U x (fun i => ‖g i‖) := by
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact p.fst.abs.mx p.snd.abs

theorem norm3 {g : ι → ℝ × ℝ × ℝ} (p : Writes U x g) : Writes U x (fun i => ‖g i‖) := by
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact p.fst.abs.mx p.snd.norm2

end Writes

theorem Writes.select {J : Type} [Finite J] (g : J → ι → Y)
    (d : ∀ j, Writes U x (g j)) (w : ∀ i ∈ U, ∃ j, y i = g j i) : Writes U x y := by
  unfold Writes at d
  choose A a t using d
  refine ⟨⋃ j, A j,finite_iUnion a,?_⟩
  intro i h
  obtain ⟨j,e⟩ := w i h
  obtain ⟨b,m,r⟩ := t j i h
  exact ⟨b,mem_iUnion.mpr ⟨j,m⟩,e.trans r⟩

theorem Form.comp {D : Set Y} {f : Y → Z} (p : Form D f) (q : Writes U x y)
    (m : MapsTo y U D) : Writes U x (fun i => f (y i)) :=
  q.trans (p.reparam m)

end
end Tame.Poly
end
end

/-! ## PlaneApprox -/
section

/-!
# Approximation on compact planar sets

Weight the samples by the positive parts of the tent functions on a finite
cover. Keeping the denominator makes the numerator piecewise affine, for
a target of any dimension.
-/
@[expose] public section
namespace Tame
open Set Metric Poly
noncomputable section
local notation "P" => ℝ × ℝ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem plane_approx {K : Set P} (cp : IsCompact K) (f : C(↥K,E))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (F : P → E) (r : C(P,ℝ)), Continuous F ∧
      (∃ S : Set (P →ᵃ[ℝ] E), S.Finite ∧ ∀ x, ∃ a ∈ S, F x = a x) ∧
      ∀ x : K, ‖F x.val - r x • f x‖ < r x * ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp cp
  obtain ⟨δ,hd,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε he
  obtain ⟨s,cov⟩ := cp.elim_finite_subcover (fun y : K => ball y.val δ)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hd⟩)
  let w (y : K) (x : P) := max 0 (δ - ‖x - y.val‖)
  let T (y : K) (x : P) := w y x • f y
  have cw (y : K) : Continuous (w y) :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  let r : C(P,ℝ) := ⟨fun x => ∑ y ∈ s, w y x,continuous_finsetSum _ (fun y _ => cw y)⟩
  refine ⟨∑ y ∈ s, T y,r,?_,?_,?_⟩
  · exact Finset.sum_induction T Continuous (fun _ _ a b => a.add b)
      continuous_const (fun y _ => (cw y).smul continuous_const)
  · apply Finset.sum_induction T
      (fun G => ∃ A : Set (P →ᵃ[ℝ] E), A.Finite ∧ ∀ x, ∃ a ∈ A, G x = a x)
    · rintro F G ⟨A,i,u⟩ ⟨B,j,v⟩
      refine ⟨_,i.image2 (· + ·) j,fun x => ?_⟩
      obtain ⟨a,ma,e⟩ := u x
      obtain ⟨b,mb,t⟩ := v x
      exact ⟨a+b,mem_image2_of_mem ma mb,congrArg₂ (· + ·) e t⟩
    · exact ⟨{0},finite_singleton _,fun _ => ⟨0,rfl,rfl⟩⟩
    intro y _
    have form : Form univ (w y) := (Writes.const _ id 0).mx ((Writes.const _ id δ).sub
      ((Writes.ident _ id).sub (Writes.const _ id y.val)).norm2)
    obtain ⟨A,i,u⟩ := form
    let g := (LinearMap.toSpanSingleton ℝ E (f y)).toAffineMap
    refine ⟨_,i.image g.comp,fun x => ?_⟩
    obtain ⟨a,m,e⟩ := u x (mem_univ _)
    exact ⟨g.comp a,mem_image_of_mem _ m,congrArg g e⟩
  intro x
  obtain ⟨a,ha,near⟩ := mem_iUnion₂.mp (cov x.property)
  have nn (y : K) : 0 ≤ w y x.val := le_max_left _ _
  have pos : 0 < w a x.val := by
    rw [mem_ball,dist_eq_norm] at near
    exact (sub_pos.mpr near).trans_le (le_max_right _ _)
  change ‖(∑ y ∈ s, T y) x.val - (∑ y ∈ s, w y x.val) • f x‖ < (∑ y ∈ s, w y x.val) * ε
  rw [Finset.sum_apply,Finset.sum_smul,←Finset.sum_sub_distrib,Finset.sum_mul]
  have bound (y : K) (hy : 0 < w y x.val) :
      ‖T y x.val - w y x.val • f x‖ < w y x.val * ε := by
    have d : ‖x.val - y.val‖ < δ := sub_pos.mp ((lt_max_iff.mp hy).resolve_left (lt_irrefl _))
    have close : dist y x < δ := by rw [dist_comm]; exact (dist_eq_norm x.val y.val).trans_lt d
    unfold T
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (nn y)]
    exact mul_lt_mul_of_pos_left ((dist_eq_norm (f y) (f x)).symm.trans_lt (small close)) hy
  refine (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum ?_ ⟨a,ha,bound a pos⟩)
  intro y _
  rcases (nn y).eq_or_lt with e|p
  · simp [T,←e]
  exact (bound y p).le

end
end Tame
end
end

/-! ## PlanePerturb -/
section

/-!
# Translating a finite list of affine formulas

Outside the images of the nonsurjective pieces each formula contributes
at most one preimage, and none at all if the target has dimension above two.
-/
@[expose] public section
namespace Tame
open Set Function Topology
noncomputable section
local notation "P" => (ℝ × ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem regular_value_open (a : P →ᵃ[ℝ] E) :
    ∃ U : Set E, IsOpen U ∧ Dense U ∧ ∀ p ∈ U, ∀ x, a x = p → Surjective a.linear := by
  by_cases h : Surjective a.linear
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ _ _ => h⟩
  have small : Dense (a.linear.range : Set E)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl,← not_nonempty_iff_eq_empty]
    exact fun n => h (LinearMap.range_eq_top.mp (a.linear.range.eq_top_of_nonempty_interior' n))
  let T := Homeomorph.subRight (a 0)
  refine ⟨T ⁻¹' (a.linear.range : Set E)ᶜ,
    a.linear.range.isClosed_of_finiteDimensional.isOpen_compl.preimage T.continuous,
    small.preimage T.isOpenMap,?_⟩
  rintro _ m x rfl
  exact False.elim (m ⟨_,a.linear_apply_vsub x 0⟩)

theorem plane_perturb (dim : 2 ≤ Module.finrank ℝ E) (F : P → E)
    (pl : ∃ S : Set (P →ᵃ[ℝ] E), S.Finite ∧ ∀ x, ∃ a ∈ S, F x = a x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : E, ‖p‖ < ε ∧ {x | F x = p}.Finite ∧ (∀ x, F x = p → Module.finrank ℝ E = 2) := by
  obtain ⟨S,hS,pick⟩ := pl
  have : Countable S := hS.countable.to_subtype
  choose U op den good using fun a : P →ᵃ[ℝ] E => regular_value_open a
  have dense : Dense (⋂ i : S, U i.val) :=
    dense_iInter_of_isOpen (fun i => op i.val) (fun i => den i.val)
  obtain ⟨p,reg,small⟩ := dense.exists_dist_lt 0 he
  have sur (a) (ha : a ∈ S) := good a p (mem_iInter.mp reg ⟨a,ha⟩)
  have two : Module.finrank ℝ P = 2 := by simp [Module.finrank_prod]
  have rank (a) (ha : a ∈ S) (x) (eq : a x = p) : Module.finrank ℝ E = 2 :=
    le_antisymm ((LinearMap.finrank_le_finrank_of_surjective (sur a ha x eq)).trans_eq two) dim
  have each : ∀ a ∈ S, {x | a x = p}.Finite := by
    intro a ha
    apply Set.Subsingleton.finite
    intro x hx y hy
    have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (two.trans (rank a ha x hx).symm)).mpr (sur a ha x hx)
    exact (a.linear_injective_iff.mp inj) (Eq.trans hx (Eq.symm hy))
  refine ⟨p,by simpa [dist_comm] using small,(hS.biUnion each).subset ?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,e⟩ := pick x
    exact mem_biUnion ha (e.symm.trans hx)
  intro x hx
  obtain ⟨a,ha,e⟩ := pick x
  exact rank a ha x (e.symm.trans hx)

end
end Tame

end
end

/-! ## PlaneFiniteApprox -/
section

/-! A positive lower bound for the error margin allows one translation
for the whole compact set. The same bound keeps the denominator away
from zero, so we can normalize on the entire plane. -/
@[expose] public section
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)

theorem plane_finite_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : 2 ≤ Module.finrank ℝ E)
    {K : Set P} (cp : IsCompact K) (f : C(↥K,E)) {ε : ℝ} (he : 0 < ε) :
    ∃ F : P → E, Continuous F ∧ {x | F x = 0}.Finite ∧
      (∀ x, F x = 0 → Module.finrank ℝ E = 2) ∧
      ∀ x : K, dist (F x.val) (f x) < ε := by
  obtain ⟨F,r,cf,pl,ap⟩ := plane_approx cp f he
  have : CompactSpace K := isCompact_iff_compactSpace.mp cp
  have cr := r.continuous.comp (continuous_subtype_val (p := (· ∈ K)))
  have c : Continuous (fun x : K => r x * ε - ‖F x.val - r x • f x‖) :=
    (cr.mul continuous_const).sub
      (((cf.comp continuous_subtype_val).sub (cr.smul f.continuous)).norm)
  obtain ⟨δ,pos,lower⟩ := isCompact_univ.exists_forall_le' c.continuousOn
    (fun x _ => sub_pos.mpr (ap x))
  obtain ⟨p,small,fin,rank⟩ := plane_perturb dim F pl pos
  let w (x : P) := max (δ / ε) (r x)
  have posw (x) : 0 < w x := (div_pos pos he).trans_le (le_max_left _ _)
  have nz (x : P) : (w x)⁻¹ • (F x - p) = 0 ↔ F x = p := by
    rw [smul_eq_zero,or_iff_right (inv_ne_zero (posw x).ne'),sub_eq_zero]
  refine ⟨fun x => (w x)⁻¹ • (F x - p),
    ((continuous_const.max r.continuous).inv₀ (fun x => (posw x).ne')).smul
      (cf.sub continuous_const),
    fin.subset (fun x h => (nz x).mp h),fun x h => rank x ((nz x).mp h),?_⟩
  intro x
  have m := lower x (mem_univ _)
  have e : w x.val = r x := max_eq_right ((div_le_iff₀ he).mpr
    (m.trans (sub_le_self _ (norm_nonneg _))))
  rw [dist_eq_norm,← inv_smul_smul₀ (posw x.val).ne' (f x),← smul_sub,
    norm_smul_of_nonneg (inv_nonneg.mpr (posw x.val).le),inv_mul_lt_iff₀ (posw x.val),e,sub_right_comm]
  exact (norm_sub_le _ _).trans_lt (lt_sub_iff_add_lt'.mp (small.trans_le m))

end Tame

end
end

/-! ## Foundations -/
section


@[expose] public section

section
/-! ## Annulus -/

/-!
# From a proper exterior disk to a disk spanning the core

The closed tube is the product of the parameter circle and a closed
square, using the maximum norm on ℝ × ℝ. Its radial annulus meets the
exterior disk only along their common boundary curve. Concatenating in
the radial parameter gives a map of the cylinder which identifies exactly
the points on its last circle. It therefore embeds the cone on the circle.
-/

namespace WeakSakuma
open Set Topology
open scoped unitInterval
noncomputable section
local notation "𝕋₁" => AddCircle (1 : ℝ)

variable {X : Type*} [TopologicalSpace X]

/-- A parametrized disk, with the boundary at height zero and the
center represented by the collapsed circle at height one. -/
def IsSpanningDisk (C : 𝕋₁ → X) (D : 𝕋₁ × I → X) : Prop :=
  Continuous D ∧ (∀ s, D (s,0) = C s) ∧
    ∀ p q, D p = D q ↔ p = q ∨ p.2 = 1 ∧ q.2 = 1


end
end WeakSakuma

end

section
/-! ## Tower -/

/-!
# Descent of the coincidence count in a tower of covers

A stage records the map of the original compact disk into its current
neighborhood. A lift can be restricted to a new neighborhood upstairs.
The count always uses the original pieces of the coincidence relation,
including those from degenerate triangles. No subdivision upstairs is
counted.
-/

namespace WeakSakuma.Tower
open Set Function Topology
noncomputable section

variable {D : Type*} [TopologicalSpace D]

section Factor
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- The identity and a section followed backwards along the projection
are lifts agreeing at a point. Thus a connected cover with a section is
one-to-one. This works for any number of sheets. -/
theorem injective_of_section [PreconnectedSpace E] {q : E → X} (cover : IsCoveringMap q)
    {s : X → E} (cs : Continuous s) (hs : ∀ x, q (s x) = x) : Injective q := by
  intro x y h
  have eq : s ∘ q = id := cover.eq_of_comp_eq (cs.comp cover.continuous) continuous_id
    (funext fun z => hs (q z)) (s (q x)) (congrArg s (hs _))
  exact (congrFun eq x).symm.trans ((congrArg s h).trans (congrFun eq y))

end Factor

/-- The codomain can change at every level. -/
structure Stage (D : Type*) [TopologicalSpace D] where
  X : Type
  [top : TopologicalSpace X]
  [haus : T2Space X]
  f : D → X
  cf : Continuous f

attribute [instance] Stage.top Stage.haus

structure ConnectedCover (X : Type) [TopologicalSpace X] where
  E : Type
  [top : TopologicalSpace E]
  [haus : T2Space E]
  [conn : ConnectedSpace E]
  q : E → X
  cov : IsCoveringMap q
  onto : Surjective q
  multi : ¬ Injective q

attribute [instance] ConnectedCover.top ConnectedCover.haus ConnectedCover.conn

/-- The optional restriction to exactly two sheets. -/
def ConnectedCover.Two {X : Type} [TopologicalSpace X] (p : ConnectedCover X) : Prop :=
  ∀ x, ∃ u v, u ≠ v ∧ p.q u = x ∧ p.q v = x ∧ ∀ y, p.q y = x → y = u ∨ y = v

/-- An ascent from the full image into a connected cover. -/
structure Ascent (A B : Stage D) where
  p : ConnectedCover A.X
  j : B.X → p.E
  cj : Continuous j
  inj : Injective j
  lift : ∀ x, p.q (j (B.f x)) = A.f x
  full : Surjective A.f

variable {A B C : Stage D} {ι : Type*}

/-- The lift can destroy identifications, but cannot create any. -/
theorem Ascent.down (u : Ascent A B) {x y : D} (eq : B.f x = B.f y) : A.f x = A.f y :=
  (u.lift x).symm.trans ((congrArg (u.p.q ∘ u.j) eq).trans (u.lift y))

theorem Ascent.loss [CompactSpace D] (u : Ascent A B) :
    ∃ x y, A.f x = A.f y ∧ B.f x ≠ B.f y := by
  by_contra! h
  obtain ⟨r,hr⟩ := u.full.hasRightInverse
  let s := u.j ∘ B.f ∘ r
  have eq : s ∘ A.f = u.j ∘ B.f :=
    funext fun x => congrArg u.j (h _ _ (hr _))
  have cs : Continuous s := (IsQuotientMap.of_surjective_continuous u.full A.cf).continuous_iff.mpr
    (eq.symm ▸ (u.cj.comp B.cf))
  exact u.p.multi (injective_of_section u.p.cov cs (fun x => (u.lift _).trans (hr x)))

/-- Propagation of equality on a whole connected piece uses uniqueness
of continuous lifts. This applies at every level, irrespective of whether
the map there is affine. -/
theorem Ascent.propagate (u : Ascent A B) {S : Set (D × D)} (conn : IsPreconnected S)
    (base : ∀ p ∈ S, A.f p.1 = A.f p.2) {a : D × D}
    (ha : a ∈ S) (eq : B.f a.1 = B.f a.2) :
    ∀ p ∈ S, B.f p.1 = B.f p.2 := by
  let r : D × D → u.p.E := fun p => u.j (B.f p.1)
  let s : D × D → u.p.E := fun p => u.j (B.f p.2)
  have cr : Continuous r := u.cj.comp (B.cf.comp continuous_fst)
  have cs : Continuous s := u.cj.comp (B.cf.comp continuous_snd)
  have both : EqOn (u.p.q ∘ r) (u.p.q ∘ s) S := fun p hp =>
    (u.lift p.1).trans ((base p hp).trans (u.lift p.2).symm)
  have same := u.p.cov.eqOn_of_comp_eqOn conn cr.continuousOn cs.continuousOn
    both ha (congrArg u.j eq)
  exact fun p hp => u.inj (same hp)

def Survives (P : ι → Set (D × D)) (A : Stage D) (i : ι) : Prop :=
  ∃ p ∈ P i, A.f p.1 = A.f p.2

/-- An invariant of the whole tower. Every present coincidence lies in
an original piece. On each such piece equality holds everywhere or nowhere. -/
structure Tracks (P : ι → Set (D × D)) (A : Stage D) : Prop where
  covers : ∀ x y, A.f x = A.f y → ∃ i, (x,y) ∈ P i
  whole : ∀ i, Survives P A i → ∀ p ∈ P i, A.f p.1 = A.f p.2

variable {P : ι → Set (D × D)}

theorem Tracks.up (h : Tracks P A) (conn : ∀ i, IsPreconnected (P i))
    (u : Ascent A B) : Tracks P B where
  covers x y eq := h.covers x y (u.down eq)
  whole i hi := by
    obtain ⟨p,hp,eq⟩ := hi
    exact u.propagate (conn i) (h.whole i ⟨p,hp,u.down eq⟩) hp eq

section Count
variable [Fintype ι]

def alive (P : ι → Set (D × D)) (A : Stage D) : Finset ι := by
  classical
  exact Finset.univ.filter (Survives P A)

theorem mem_alive {i : ι} : i ∈ alive P A ↔ Survives P A i := by
  classical
  simp [alive]

theorem Tracks.decrease [CompactSpace D] (h : Tracks P A)
    (conn : ∀ i, IsPreconnected (P i)) (u : Ascent A B) :
    (alive P B).card < (alive P A).card := by
  have sub : alive P B ⊆ alive P A := by
    intro i hi
    obtain ⟨p,hp,eq⟩ := mem_alive.mp hi
    exact mem_alive.mpr ⟨p,hp,u.down eq⟩
  obtain ⟨x,y,eq,loss⟩ := u.loss
  obtain ⟨i,hi⟩ := h.covers x y eq
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset sub).mpr
  exact ⟨i,mem_alive.mpr ⟨(x,y),hi,eq⟩,fun hs =>
    loss ((h.up conn u).whole i (mem_alive.mp hs) (x,y) hi)⟩

end Count

section Triangles

variable {n : ℕ} (A : Stage D) (U : Fin n → Set D)

/-- Ordered pairs of original triangles suffice throughout the tower. -/
def coincidences (i : Fin n × Fin n) : Set (D × D) :=
  {p | p.1 ∈ U i.1 ∧ p.2 ∈ U i.2 ∧ A.f p.1 = A.f p.2}

theorem tracks_initial (cover : ∀ x, ∃ i, x ∈ U i) :
    Tracks (coincidences A U) A where
  covers x y eq := by
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨j,hj⟩ := cover y
    exact ⟨(i,j),hi,hj,eq⟩
  whole _ _ _ hp := hp.2.2

end Triangles

open unitInterval

/-- Contract the source, lift from any point of the initial fiber, and take the other end. -/
theorem contractible_lift [ContractibleSpace D] {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] {q : E → X} (cov : IsCoveringMap q) (onto : Surjective q)
    (f : D → X) (cf : Continuous f) :
    ∃ g : D → E, Continuous g ∧ ∀ y, q (g y) = f y := by
  obtain ⟨x,hom⟩ := (id_nullhomotopic D).comp_right (⟨f,cf⟩ : C(D,X))
  obtain ⟨H⟩ := hom.symm
  obtain ⟨e,he⟩ := onto x
  let t := ContinuousMap.const D e
  have zero : ∀ y, H (0,y) = q (t y) := fun y => (H.map_zero_left y).trans he.symm
  let G := cov.liftHomotopy H.toContinuousMap t zero
  refine ⟨fun y => G (1,y),G.continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  exact fun y => (congrFun (cov.liftHomotopy_lifts H.toContinuousMap t zero)
    (1,y)).trans (H.map_one_left y)

end
end WeakSakuma.Tower

end

section
/-! ## Terminal -/

/-!
# The terminal finite chain argument

All coefficients are bits. The cochains are functions on finite index
sets, and chains are linear functionals on cochains. On a connected
piece, coefficients of a cycle agree across adjacent faces. A boundary
edge forces their common value to vanish.
-/

namespace WeakSakuma.Terminal

open Module
noncomputable section

abbrev Bit := ZMod 2
abbrev Bits (I : Type) := I → Bit
abbrev Vec (n : ℕ) := Bits (Fin n)

variable {I J : Type} [Fintype I] [Fintype J]

/-- The elementary cochain at one simplex. -/
def atom {A : Type} [Fintype A] (i : A) : Bits A := Pi.basisFun Bit A i

/-- An incidence graph contains the step i to j if one column has
exactly the two indicated entries (in characteristic two). -/
def Across (d : Bits I →ₗ[Bit] Bits J) (i j : J) : Prop :=
  ∃ e : I, d (atom e) = atom i + atom j

def Joined (d : Bits I →ₗ[Bit] Bits J) : Prop :=
  ∃ root : J, ∀ j, Relation.ReflTransGen (Across d) root j

theorem cancel_bit {x y : Bit} (h : x + y = 0) : x = y :=
  (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two y)

/-- A cycle has constant coefficients on each component of the
adjacency graph. -/
theorem propagate (d : Bits I →ₗ[Bit] Bits J) {φ : Dual Bit (Bits J)}
    (cycle : d.dualMap φ = 0) {i j : J} (path : Relation.ReflTransGen (Across d) i j) :
    φ (atom i) = φ (atom j) := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨e,he⟩ := step
    have z : φ (d (atom e)) = 0 := DFunLike.congr_fun cycle (atom e)
    rw [he, map_add] at z
    exact ih.trans (cancel_bit z)

/-- A boundary facet forces the common coefficient to vanish. -/
theorem full_rank {d : Bits I →ₗ[Bit] Bits J} (conn : Joined d)
    (single : ∃ (e : I) (j : J), d (atom e) = atom j) :
    finrank Bit (LinearMap.range d) = Fintype.card J := by
  obtain ⟨root,paths⟩ := conn
  obtain ⟨e,j,he⟩ := single
  have zero : LinearMap.ker d.dualMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro φ h
    have z : φ (d (atom e)) = 0 := DFunLike.congr_fun h (atom e)
    rw [he] at z
    apply (Pi.basisFun Bit J).ext
    intro i
    exact ((propagate d h (paths i)).symm.trans (propagate d h (paths j))).trans z
  have h := d.dualMap.finrank_range_add_finrank_ker
  rw [zero, LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq, finrank_pi] at h
  simpa using h

/-- A two-skeleton. No local manifold conditions are imposed here. -/
structure Skeleton where
  v : ℕ
  e : ℕ
  f : ℕ
  left : Fin e → Fin v
  right : Fin e → Fin v
  i : Fin f → Fin e
  j : Fin f → Fin e
  k : Fin f → Fin e

def readBit {A : Type} (i : A) : Bits A →ₗ[Bit] Bit := LinearMap.proj i

namespace Skeleton
variable (S : Skeleton)

/-- The edge and triangle coboundaries, written as incidence matrices. -/
def d₀ : Vec S.v →ₗ[Bit] Vec S.e :=
  LinearMap.pi fun a => readBit (S.left a) + readBit (S.right a)

def d₁ : Vec S.e →ₗ[Bit] Vec S.f :=
  LinearMap.pi fun b => readBit (S.i b) + readBit (S.j b) + readBit (S.k b)

def chi : ℤ := S.v - (S.e : ℤ) + S.f

def Ends (e : Fin S.e) (u v : Fin S.v) : Prop :=
  (S.left e = u ∧ S.right e = v) ∨ (S.left e = v ∧ S.right e = u)

def Triangles : Prop :=
  ∀ t, ∃ u v w, S.Ends (S.i t) u v ∧ S.Ends (S.j t) v w ∧ S.Ends (S.k t) w u

/-- The condition when the double-cover construction stops. -/
def AllExact : Prop :=
  ∀ x : Fin S.e → Bit, (∀ t, x (S.i t) + x (S.j t) + x (S.k t) = 0) →
    ∃ y : Fin S.v → Bit, ∀ a, y (S.left a) + y (S.right a) = x a

theorem allExact_iff :
    S.AllExact ↔ LinearMap.ker S.d₁ ≤ LinearMap.range S.d₀ := by
  constructor
  · intro h x hx
    obtain ⟨y,hy⟩ := h x (congrFun (LinearMap.mem_ker.mp hx))
    exact ⟨y,funext hy⟩
  · intro h x hx
    obtain ⟨y,hy⟩ := h (show x ∈ LinearMap.ker S.d₁ from LinearMap.mem_ker.mpr (funext hx))
    exact ⟨y,congrFun hy⟩

theorem onEnds {a u v} (ends : S.Ends a u v) (y : Vec S.v) :
    S.d₀ y a = y u + y v := by
  change y (S.left a) + y (S.right a) = _
  rcases ends with ⟨p,q⟩ | ⟨p,q⟩
  · rw [p,q]
  rw [p,q,add_comm]

theorem complex (tri : S.Triangles) :
    LinearMap.range S.d₀ ≤ LinearMap.ker S.d₁ := by
  rintro _ ⟨y,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext t
  obtain ⟨u,v,w,p,q,r⟩ := tri t
  change S.d₀ y (S.i t) + S.d₀ y (S.j t) + S.d₀ y (S.k t) = 0
  rw [S.onEnds p,S.onEnds q,S.onEnds r]
  have l : y u + y v + (y v + y w) + (y w + y u) =
      (y u + y u) + (y v + y v) + (y w + y w) := by ac_rfl
  simp only [l,ZModModule.add_self]

theorem vertex_lower (v : Fin S.v) :
    1 ≤ finrank Bit (LinearMap.ker S.d₀) := by
  let const : Bit →ₗ[Bit] Vec S.v := LinearMap.pi fun _ => LinearMap.id
  have into (x : Bit) : const x ∈ LinearMap.ker S.d₀ := by
    apply LinearMap.mem_ker.mpr
    funext i
    exact ZModModule.add_self x
  have inj : Function.Injective (const.codRestrict _ into) :=
    fun _ _ h => congrFun (congrArg Subtype.val h) v
  simpa only [finrank_self] using LinearMap.finrank_le_finrank_of_injective inj

theorem edgeRank :
    finrank Bit (LinearMap.range S.d₁) + finrank Bit (LinearMap.ker S.d₁) = S.e := by
  simpa only [Vec,Bits,finrank_pi,Fintype.card_fin] using S.d₁.finrank_range_add_finrank_ker

theorem vertexRank :
    finrank Bit (LinearMap.range S.d₀) + finrank Bit (LinearMap.ker S.d₀) = S.v := by
  simpa only [Vec,Bits,finrank_pi,Fintype.card_fin] using S.d₀.finrank_range_add_finrank_ker

end Skeleton

end
end WeakSakuma.Terminal

end

section
/-! ## Filling -/

/-!
# Free contractions of loops

A filling keeps the two endpoints of each intermediate path together
while allowing the common endpoint to move.
-/

namespace WeakSakuma
open unitInterval
variable {X : Type*} [TopologicalSpace X]

def Fills (u : I → X) : Prop :=
  ∃ H : I × I → X, Continuous H ∧ (∀ t, H (0,t) = u t) ∧
    (∀ t, H (1,t) = H (1,0)) ∧ (∀ s, H (s,0) = H (s,1))

theorem Fills.map {u : I → X} (h : Fills u) {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} (cf : Continuous f) : Fills (f ∘ u) := by
  obtain ⟨H,c,z,o,e⟩ := h
  exact ⟨f ∘ H, cf.comp c, fun t => congrArg f (z t), fun t => congrArg f (o t),
    fun s => congrArg f (e s)⟩

theorem Fills.of_homotopy {u v : I → X} (h : Fills u) (H : I × I → X)
    (c : Continuous H) (z : ∀ t, H (0,t) = u t) (o : ∀ t, H (1,t) = v t)
    (e : ∀ s, H (s,0) = H (s,1)) : Fills v := by
  obtain ⟨G,cG,zG,oG,eG⟩ := h
  let U : C(I, X) := ⟨u, by
    rw [← funext z]
    exact c.comp (continuous_const.prodMk continuous_id)⟩
  let V : C(I, X) := ⟨v, by
    rw [← funext o]
    exact c.comp (continuous_const.prodMk continuous_id)⟩
  let P (f : C(I, X)) := f 0 = f 1
  let A : ContinuousMap.HomotopyWith U V P :=
    { toFun := H, continuous_toFun := c, map_zero_left := z, map_one_left := o, prop' := e }
  let B : ContinuousMap.HomotopyWith U (ContinuousMap.const I (G (1,0))) P :=
    { toFun := G, continuous_toFun := cG, map_zero_left := zG, map_one_left := oG, prop' := eG }
  let F := A.symm.trans B
  exact ⟨F, F.continuous, F.map_zero_left,
    fun t => (F.map_one_left t).trans (F.map_one_left 0).symm, F.prop'⟩

open Set

/-- The two routes around the filling square are homotopic. Cancel the
path of the moving basepoint to obtain a homotopy fixing the basepoint. -/
theorem fills_iff {x : X} (p : Path x x) : Fills p ↔ Path.Homotopic p (Path.refl x) := by
  constructor
  · rintro ⟨H,c,z,o,e⟩
    let A : (⟨p,p.continuous⟩ : C(I,X)).Homotopy (ContinuousMap.const I (H (1,0))) :=
      ⟨⟨H,c⟩,z,o⟩
    let r : Path x (H (1,0)) := (A.evalAt 0).cast p.source.symm rfl
    have k : (p.trans r).Homotopic r := by
      obtain ⟨h⟩ := Path.Homotopic.map_trans_evalAt A Path.id
      refine Path.Homotopic.trans ?_ (Path.Homotopic.trans_refl r)
      refine ⟨(h.pathCast p.source.symm rfl).cast ?_ rfl⟩
      rw [Path.cast_trans _ _ _ p.target.symm]
      have eq : (A.evalAt 1).cast p.target.symm rfl = r :=
        Path.ext (funext fun t => (e t).symm)
      rw [eq]
      rfl
    have back := Path.Homotopic.trans_symm r
    exact (Path.Homotopic.trans_refl p).symm.trans
      (((Path.Homotopic.refl p).hcomp back.symm).trans
        ((Path.Homotopic.trans_assoc p r r.symm).symm.trans
          ((k.hcomp (Path.Homotopic.refl _)).trans back)))
  · rintro ⟨F⟩
    exact ⟨F,F.continuous_toFun,F.map_zero_left,
      fun t => (F.map_one_left t).trans (F.map_one_left 0).symm,
      fun s => (Path.Homotopy.source F s).trans (Path.Homotopy.target F s).symm⟩

end WeakSakuma

end

section
/-! ## Slope -/

/-!
# Canonical torus loops

The torus is parametrized by two copies of the reals modulo one.
The exterior map may have arbitrary target space.
-/
namespace WeakSakuma
noncomputable section
abbrev T := AddCircle (1:ℝ)
abbrev Tor := T × T
abbrev I := unitInterval

def modOne (x : ℝ) : T := x

theorem modOne_cont : Continuous modOne := AddCircle.continuous_mk' (1:ℝ)

@[simp] theorem modOne_zero : modOne 0 = 0 := AddCircle.coe_zero (1:ℝ)

@[simp] theorem modOne_integer (n : ℤ) : modOne n = 0 :=
  (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n,by simp⟩

theorem modOne_add (a b : ℝ) : modOne (a+b) = modOne a + modOne b :=
  AddCircle.coe_add _ _ _

theorem modOne_zmul (n : ℤ) (a : ℝ) : modOne (n*a) = n • modOne a := by
  rw [← zsmul_eq_mul]
  exact AddCircle.coe_zsmul _

def torusLoop (n m : ℤ) (t : I) : Tor := (modOne (n*t.val), modOne (m*t.val))

@[simp] theorem torusLoop_zero (n m : ℤ) : torusLoop n m 0 = (0,0) := by
  simp [torusLoop]

@[simp] theorem torusLoop_one (n m : ℤ) : torusLoop n m 1 = (0,0) := by
  simp [torusLoop]

theorem torusLoop_cont (n m : ℤ) : Continuous (torusLoop n m) :=
  (modOne_cont.comp (continuous_const.mul continuous_subtype_val)).prodMk
    (modOne_cont.comp (continuous_const.mul continuous_subtype_val))

def twist (m : ℤ) (s : T) : Tor := (s, m • s)

theorem torusLoop_unit (m : ℤ) (t : I) :
    torusLoop 1 m t = twist m (modOne t.val) := by
  simp [torusLoop,twist,modOne_zmul]

variable {X : Type*} [TopologicalSpace X] {f : Tor → X}

def canonical (cf : Continuous f) (n m : ℤ) : Path (f (0,0)) (f (0,0)) where
  toFun := f ∘ torusLoop n m
  continuous_toFun := cf.comp (torusLoop_cont n m)
  source' := by simp
  target' := by simp

def interp (a : I → ℝ) (n : ℤ) (z : I × I) :=
  (1-z.1.val) * a z.2 + z.1.val * (n*z.2.val)

theorem interp_cont {a : I → ℝ} (h : Continuous a) (n : ℤ) :
    Continuous (interp a n) := by unfold interp; fun_prop

theorem interp_closed {a : I → ℝ} {n : ℤ} (e : a 1 = a 0 + n) (s : I) :
    modOne (interp a n (s,0)) = modOne (interp a n (s,1)) := by
  have eq : interp a n (s,1) = interp a n (s,0) + n := by
    simp [interp,e]
    ring
  rw [eq,modOne_add,modOne_integer,add_zero]

def liftPair (a b : I → ℝ) (t : I) : Tor := (modOne (a t),modOne (b t))

def linearSeg (x : ℝ) (n : ℤ) : Path x (x+n) where
  toFun t := x + n * t.val
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def brokenSeg (n k : ℤ) : I → ℝ :=
  (linearSeg 0 n).trans (linearSeg (0+n) k)

theorem brokenSeg_cont (n k : ℤ) : Continuous (brokenSeg n k) :=
  ((linearSeg 0 n).trans (linearSeg (0+n) k)).continuous

theorem brokenSeg_diff (n k : ℤ) :
    brokenSeg n k 1 = brokenSeg n k 0 + ↑(n+k) := by
  simp [brokenSeg]

theorem canonical_concat (cf : Continuous f) (n m k l : ℤ) :
    (⇑((canonical cf n m).trans (canonical cf k l))) =
      f ∘ liftPair (brokenSeg n k) (brokenSeg m l) := by
  funext t
  simp only [Function.comp_apply, liftPair, brokenSeg, Path.trans_apply]
  split
  · simp [canonical,torusLoop,linearSeg]
  · simp [canonical,torusLoop,linearSeg,modOne_add]

end
end WeakSakuma

end

section
/-! ## Square -/

/-!
# The four sides of the square

The map starts at (1,1) and traverses each edge in one quarter of a turn.
Its domain is the additive circle of period one. The target carries the
maximum norm, so this parametrizes exactly its unit sphere.
-/

namespace WeakSakuma
open Set Metric
noncomputable section

def squareParam (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1/4 then (1-8*t,1)
  else if t ≤ 1/2 then (-1,3-8*t)
  else if t ≤ 3/4 then (8*t-5,-1)
  else (1,8*t-7)

theorem squareParam_cont : Continuous squareParam := by
  have c : Continuous (fun t : ℝ => if t ≤ 3/4 then (8*t-5,(-1 : ℝ))
      else (1,8*t-7)) := by
    refine continuous_if_le continuous_id continuous_const
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
    intro x h
    change x = 3/4 at h
    norm_num [h]
  have b : Continuous (fun t : ℝ => if t ≤ 1/2 then ((-1 : ℝ),3-8*t)
      else if t ≤ 3/4 then (8*t-5,-1) else (1,8*t-7)) := by
    refine continuous_if_le continuous_id continuous_const
      (Continuous.continuousOn (by fun_prop)) c.continuousOn ?_
    intro x h
    change x = 1/2 at h
    norm_num [h]
  unfold squareParam
  refine continuous_if_le continuous_id continuous_const
    (Continuous.continuousOn (by fun_prop)) b.continuousOn ?_
  intro x h
  change x = 1/4 at h
  norm_num [h]

theorem squareParam_end : squareParam 0 = squareParam 1 := by
  norm_num [squareParam]

/-- A diagonal through the square has center (k,k) and half-length 1 − |k|
in the maximum norm. -/
theorem diagonal_norm (k v : ℝ) : ‖(k+v,k-v)‖ = |k| + |v| := by
  simp only [Prod.norm_mk,Real.norm_eq_abs,abs_eq_max_neg,sub_eq_add_neg,neg_add,neg_neg]
  rw [max_max_max_comm,max_add_add_left,max_add_add_left,max_comm (-v),max_add_add_right]

theorem diagonal_coords (p : ℝ × ℝ) : ∃ k v : ℝ, p = (k+v,k-v) := by
  refine ⟨(p.1+p.2)/2,p.1-(p.1+p.2)/2,?_⟩
  rw [add_sub_cancel,sub_sub_eq_add_sub,← two_mul,mul_div_cancel₀ _ two_ne_zero,add_sub_cancel_left]

theorem square_lower {t : ℝ} (h : 1/2 ≤ t) :
    squareParam t = (4*t-3+(1-|4*t-3|),4*t-3-(1-|4*t-3|)) := by
  rcases h.eq_or_lt with rfl|h
  · norm_num [squareParam]
  rw [squareParam,ite_eq_right (by linarith : ¬ t ≤ 1/4)]
  rw [ite_eq_right h.not_ge]
  split
  · rw [abs_of_nonpos (by linarith : 4*t-3 ≤ 0)]
    apply Prod.ext <;> dsimp <;> ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ 4*t-3)]
    apply Prod.ext <;> dsimp <;> ring

theorem square_upper {t : ℝ} (h : t ≤ 1/2) :
    squareParam t = (1-4*t-(1-|1-4*t|),1-4*t+(1-|1-4*t|)) := by
  rw [squareParam,ite_eq_left h]
  split
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-4*t)]
    apply Prod.ext <;> dsimp <;> ring
  · rw [abs_of_nonpos (by linarith : 1-4*t ≤ 0)]
    apply Prod.ext <;> dsimp <;> ring

theorem square_times {k : ℝ} (m : |k| ≤ 1) :
    (1-k)/4 ∈ Icc (0:ℝ) 1 ∧ (3+k)/4 ∈ Icc (0:ℝ) 1 ∧
    squareParam ((1-k)/4) = (k-(1-|k|),k+(1-|k|)) ∧
    squareParam ((3+k)/4) = (k+(1-|k|),k-(1-|k|)) := by
  obtain ⟨l,r⟩ := abs_le.mp m
  have u : (1-k)/4 ≤ 1/2 := by linarith
  have v : 1/2 ≤ (3+k)/4 := by linarith
  refine ⟨⟨div_nonneg (sub_nonneg.mpr r) (by norm_num),u.trans (by norm_num)⟩,
    ⟨le_trans (by norm_num) v,by linarith⟩,?_⟩
  rw [square_upper u,square_lower v,
    mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),sub_sub_cancel,
    mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

theorem diagonal_center (k v : ℝ) : (k+v+(k-v))/2 = k := by
  rw [add_add_sub_cancel,← two_mul,mul_div_cancel_left₀ _ two_ne_zero]

/-- Each half of the boundary is parametrized by the mean of its coordinates. -/
def squareRead (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ p.2 then (1-(p.1+p.2)/2)/4 else (3+(p.1+p.2)/2)/4

theorem square_on_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖squareParam t‖ = 1 ∧ squareRead (squareParam t) = t := by
  have n (x y : ℝ) : ‖(x,y)‖ = ‖(y,x)‖ := max_comm ..
  have f : (4:ℝ) ≠ 0 := by norm_num
  rcases le_or_gt t (1/2) with l|l
  · have a : 0 ≤ 1-|1-4*t| := sub_nonneg.mpr (abs_le.mpr ⟨by linarith,by linarith [ht.1]⟩)
    rw [square_upper l,n,diagonal_norm,abs_of_nonneg a,add_sub_cancel]
    refine ⟨rfl,?_⟩
    simp only [squareRead,ite_eq_left ((sub_le_self _ a).trans (le_add_of_nonneg_right a))]
    rw [add_comm (_-_),diagonal_center,sub_sub_cancel,mul_div_cancel_left₀ _ f]
  have a : 0 < 1-|4*t-3| := sub_pos.mpr (abs_lt.mpr ⟨by linarith,by linarith [ht.2]⟩)
  rw [square_lower l.le,diagonal_norm,abs_of_nonneg a.le,add_sub_cancel]
  refine ⟨rfl,?_⟩
  simp only [squareRead,ite_eq_right ((sub_lt_self _ a).trans (lt_add_of_pos_right _ a)).not_ge]
  rw [diagonal_center,add_sub_cancel,mul_div_cancel_left₀ _ f]

theorem squareParam_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    squareParam t ∈ sphere (0 : ℝ × ℝ) 1 := by
  rw [mem_sphere,dist_zero_right]
  rcases h.2.eq_or_lt with rfl|m
  · rw [← squareParam_end]
    exact (square_on_Ico ⟨le_rfl,zero_lt_one⟩).1
  exact (square_on_Ico ⟨h.1,m⟩).1

theorem squareRead_left {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    squareRead (squareParam t) = t := (square_on_Ico ht).2

theorem squareParam_inj : InjOn squareParam (Ico (0 : ℝ) 1) :=
  fun _ hx _ hy h => (squareRead_left hx).symm.trans
    ((congrArg squareRead h).trans (squareRead_left hy))

theorem squareRead_right {p : ℝ × ℝ} (h : ‖p‖ = 1) :
    squareRead p ∈ Icc (0 : ℝ) 1 ∧ squareParam (squareRead p) = p := by
  obtain ⟨k,v,rfl⟩ := diagonal_coords p
  rw [diagonal_norm] at h
  obtain ⟨a,b,c,d⟩ := square_times ((le_add_of_nonneg_right (abs_nonneg v)).trans h.le)
  have hv : 1-|k| = |v| := sub_eq_iff_eq_add'.mpr h.symm
  simp only [squareRead,diagonal_center]
  rcases le_or_gt v 0 with n|n
  · rw [ite_eq_left ((add_le_of_nonpos_right n).trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right n)))]
    exact ⟨a,by rw [c,hv,abs_of_nonpos n,sub_neg_eq_add,← sub_eq_add_neg]⟩
  rw [ite_eq_right ((sub_lt_self _ n).trans (lt_add_of_pos_right _ n)).not_ge]
  exact ⟨b,by rw [d,hv,abs_of_pos n]⟩

theorem squareParam_surj (p : sphere (0 : ℝ × ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, squareParam t = p.val :=
  ⟨_,squareRead_right (by simpa only [mem_sphere,dist_zero_right] using p.property)⟩

def sqMap (s : AddCircle (1 : ℝ)) : sphere (0 : ℝ × ℝ) 1 :=
  ⟨AddCircle.liftIco 1 0 squareParam s, by
    obtain ⟨t,h,rfl⟩ := AddCircle.eq_coe_Ico s
    rw [AddCircle.liftIco_zero_coe_apply h]
    exact squareParam_mem ⟨h.1,h.2.le⟩⟩

theorem liftIcc_val {Y : Type*} {f : ℝ → Y} (e : f 0 = f 1)
    {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : AddCircle.liftIco 1 0 f t = f t := by
  rcases h.2.eq_or_lt with he|lt
  · subst t
    rw [show ((1 : ℝ) : T) = 0 from AddCircle.coe_period _,← e]
    exact AddCircle.liftIco_zero_coe_apply (f := f) (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  exact AddCircle.liftIco_zero_coe_apply (f := f) (show t ∈ Ico 0 1 from ⟨h.1,lt⟩)

theorem sqMap_val {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    (sqMap t).val = squareParam t := liftIcc_val squareParam_end h

theorem sqMap_bijective : Function.Bijective sqMap := by
  constructor
  · intro s t eq
    obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico s
    obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico t
    have e := congrArg Subtype.val eq
    rw [sqMap_val ⟨hx.1,hx.2.le⟩,sqMap_val ⟨hy.1,hy.2.le⟩] at e
    rw [squareParam_inj hx hy e]
  · intro p
    obtain ⟨t,h,e⟩ := squareParam_surj p
    exact ⟨t,Subtype.ext ((sqMap_val h).trans e)⟩

/-- The counterclockwise piecewise linear parametrization of the unit square. -/
def square : AddCircle (1 : ℝ) ≃ₜ sphere (0 : ℝ × ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective sqMap sqMap_bijective)
    (show Continuous sqMap from (AddCircle.liftIco_zero_continuous squareParam_end
      squareParam_cont.continuousOn).subtype_mk _)

theorem square_apply {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    (square t).val = squareParam t := sqMap_val h

end
end WeakSakuma

end

section
/-! ## Puncture -/

/-!
# Moving the point at infinity

Radial inversion about a finite point extends to the compactification
by exchanging the center with infinity. Only the norm is used.
-/

namespace WeakSakuma
open Set Filter Topology OnePoint
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Puncture

def invAt (p x : E) := (dist x p)⁻¹ ^ 2 • (x - p) + p

theorem dist_invAt (p x : E) : dist (invAt p x) p = (dist x p)⁻¹ := by
  rcases eq_or_ne x p with rfl | ne
  · simp [invAt]
  rw [invAt,dist_add_self_left,norm_smul_of_nonneg (sq_nonneg _),← dist_eq_norm,
    sq,mul_assoc,inv_mul_cancel₀ (dist_ne_zero.mpr ne),mul_one]

theorem invAt_twice {p x : E} (ne : x ≠ p) : invAt p (invAt p x) = x := by
  have sub : invAt p x - p = (dist x p)⁻¹ ^ 2 • (x - p) := add_sub_cancel_right _ _
  rw [invAt,dist_invAt,inv_inv,sub,smul_smul,← mul_pow,
    mul_inv_cancel₀ (dist_ne_zero.mpr ne),one_pow,one_smul,sub_add_cancel]

open scoped Classical in
def swap (p : E) (z : OnePoint E) : OnePoint E :=
  z.elim (↑p) fun x => if x = p then ∞ else ↑(invAt p x)

theorem swap_self (p : E) : swap p p = ∞ := by simp [swap]

theorem swap_of_ne {p x : E} (h : x ≠ p) : swap p x = ↑(invAt p x) := by
  simp [swap,h]

theorem swap_twice (p : E) : Function.Involutive (swap p) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact swap_self p
  | coe x =>
    rcases eq_or_ne x p with rfl | ne
    · rw [swap_self]; rfl
    have n : invAt p x ≠ p := dist_ne_zero.mp (by
      rw [dist_invAt]
      exact inv_ne_zero (dist_ne_zero.mpr ne))
    rw [swap_of_ne ne,swap_of_ne n,invAt_twice ne]

theorem invAt_pole (p : E) : Tendsto (invAt p) (𝓝[≠] p) (cocompact E) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop p
  simp only [dist_invAt]
  have pos : Tendsto (dist · p) (𝓝[≠] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact tendsto_iff_dist_tendsto_zero.mp (tendsto_nhdsWithin_of_tendsto_nhds
        (f := id) tendsto_id)
    · exact eventually_mem_nhdsWithin.mono fun x hx => dist_pos.mpr hx
  exact pos.inv_tendsto_nhdsGT_zero

theorem cont_finite (p : E) (x : E) : ContinuousAt (fun y : E => swap p y) x := by
  rcases eq_or_ne x p with rfl | ne
  · rw [← continuousWithinAt_compl_self,ContinuousWithinAt,swap_self]
    have limit := OnePoint.tendsto_coe_infty (X := E)
    rw [coclosedCompact_eq_cocompact] at limit
    apply (limit.comp (invAt_pole x)).congr'
    exact eventually_mem_nhdsWithin.mono fun _ h => (swap_of_ne h).symm
  have c : ContinuousAt (invAt p) x :=
    (((continuousAt_id.dist continuousAt_const).inv₀ (dist_ne_zero.mpr ne)).pow 2
      |>.smul (continuousAt_id.sub continuousAt_const)).add continuousAt_const
  apply (OnePoint.continuous_coe.continuousAt.comp c).congr_of_eventuallyEq
  exact (eventually_ne_nhds ne).mono fun _ h => swap_of_ne h

variable [FiniteDimensional ℝ E]

theorem cont (p : E) : Continuous (swap p) := by
  rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
  refine ⟨?_,continuous_iff_continuousAt.mpr (cont_finite p)⟩
  have limit : Tendsto (invAt p) (cocompact E) (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_invAt]
    exact (tendsto_dist_right_cocompact_atTop p).inv_tendsto_atTop
  apply (OnePoint.continuous_coe.continuousAt.tendsto.comp limit).congr'
  have h : ∀ᶠ x in cocompact E, x ≠ p := (isCompact_singleton (x := p)).compl_mem_cocompact
  exact h.mono fun x hx => (swap_of_ne hx).symm

def involution (p : E) : OnePoint E ≃ₜ OnePoint E where
  toFun := swap p
  invFun := swap p
  left_inv := swap_twice p
  right_inv := swap_twice p
  continuous_toFun := cont p
  continuous_invFun := cont p

end Puncture

open Puncture in
/-- The complement of any finite point in the one-point compactification
of a finite-dimensional real normed space is another copy of the space. -/
def puncture [FiniteDimensional ℝ E] (p : E) :
    ↥({(p : OnePoint E)}ᶜ : Set (OnePoint E)) ≃ₜ E := by
  let h := involution p
  have eq : h p = ∞ := swap_self p
  refine (h.subtype (q := fun z => z ∈ range (@OnePoint.some E)) ?_).trans
    OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm
  intro z
  rw [← OnePoint.compl_infty,← eq]
  exact not_congr h.injective.eq_iff.symm

end
end WeakSakuma

end

section
/-! ## Radial -/

/-!
# Retraction of a punctured square tube

Use the maximum norm on the product of two real lines. In the punctured
tube normalize the second coordinate, and away from the tube keep each
point fixed. Compactness of the closed tube supplies the inverse chart.
The overlap of the two closed pieces is exactly the square boundary.
-/
namespace WeakSakuma.Radial
open Set Function Topology
noncomputable section

abbrev Domain := AddCircle (1 : ℝ) × (ℝ × ℝ)
def Tube : Set Domain := {p | ‖p.2‖ ≤ 1}
def OpenTube : Set Domain := {p | ‖p.2‖ < 1}

variable {X : Type*}

def core (F : Domain → X) : Set X := F '' {p | p.2 = 0}
def exterior (F : Domain → X) : Set X := (F '' OpenTube)ᶜ

theorem compact_tube : IsCompact Tube := by
  have eq : Tube = (univ : Set (AddCircle (1 : ℝ))) ×ˢ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    ext p
    simp [Tube, Metric.mem_closedBall]
  rw [eq]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem mem_exterior {F : Domain → X} (hi : Set.InjOn F Tube)
    {p : Domain} (unit : ‖p.2‖ = 1) : F p ∈ exterior F := by
  rintro ⟨q,hq,eq⟩
  change ‖q.2‖ < 1 at hq
  exact hq.ne (by rw [hi hq.le unit.le eq, unit])

theorem exterior_subset (F : Domain → X) : exterior F ⊆ (core F)ᶜ := by
  rintro x hx ⟨p,hp,rfl⟩
  change p.2 = 0 at hp
  exact hx ⟨p,by simp [OpenTube,hp],rfl⟩

end
end WeakSakuma.Radial

end

section
/-! ## ComplexDisk -/

/-!
# The annulus construction on the standard closed unit disk

Polar coordinates identify the cone on the parameter circle with the
complex unit disk. A proper embedding of the latter spanning the given
slope therefore yields an embedding of the same disk spanning the core.
-/

namespace WeakSakuma
open Set Topology
open scoped unitInterval
noncomputable section
local notation "𝕋₁" => AddCircle (1 : ℝ)

abbrev StandardDisk := ↥(Metric.closedBall (0 : ℂ) 1)

def angleMap : 𝕋₁ ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def diskPoint (p : 𝕋₁ × I) : StandardDisk :=
  ⟨(1-p.2.val) • (angleMap p.1 : ℂ), by
    rw [Metric.mem_closedBall,dist_zero_right,
      norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2),Circle.norm_coe,mul_one]
    exact sub_le_self _ p.2.property.1⟩

def diskBoundary (s : 𝕋₁) := diskPoint (s,0)

@[simp] theorem diskBoundary_coe (s : 𝕋₁) :
    (diskBoundary s).val = (AddCircle.homeomorphCircle one_ne_zero s : ℂ) := by
  simp [diskBoundary,diskPoint,angleMap]

@[simp] theorem diskPoint_norm (p : 𝕋₁ × I) : ‖(diskPoint p).val‖ = 1-p.2.val :=
  (norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2) (angleMap p.1 : ℂ)).trans
    (by rw [Circle.norm_coe,mul_one])

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : 𝕋₁ ≃ₜ ↥(Metric.sphere (0 : E) 1))

/-- Both the square and the complex disk use radial coordinates. -/
def radiusPoint (p : 𝕋₁ × I) : ↥(Metric.closedBall (0 : E) 1) :=
  ⟨(1-p.2.val) • (a p.1).val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2),
      mem_sphere_zero_iff_norm.mp (a p.1).property,mul_one]
    exact sub_le_self _ p.2.property.1⟩

theorem radius_spans :
    IsSpanningDisk (fun s => radiusPoint a (s,0)) (radiusPoint a) := by
  refine ⟨((continuous_const.sub continuous_snd.subtype_val).smul
    (a.continuous.comp continuous_fst).subtype_val).subtype_mk _,fun _ => rfl,?_⟩
  have norm (p : 𝕋₁ × I) : ‖(radiusPoint a p).val‖ = 1-p.2.val := by
    rw [radiusPoint,Subtype.coe_mk,norm_smul_of_nonneg (sub_nonneg.mpr p.2.property.2),
      mem_sphere_zero_iff_norm.mp (a p.1).property,mul_one]
  intro p q
  constructor
  · intro e
    have same : p.2 = q.2 :=
      Subtype.ext (sub_right_injective ((norm p).symm.trans (by rw [e,norm])))
    by_cases h : q.2 = 1
    · exact Or.inr ⟨same.trans h,h⟩
    have nz : 1 - q.2.val ≠ 0 := sub_ne_zero.mpr (fun b => h (Subtype.ext b.symm))
    have v := congrArg Subtype.val e
    change (1-p.2.val) • (a p.1).val = (1-q.2.val) • (a q.1).val at v
    rw [same] at v
    exact Or.inl (Prod.ext (a.injective (Subtype.ext (smul_right_injective E nz v))) same)
  rintro (rfl|⟨hp,hq⟩)
  · rfl
  exact Subtype.ext (by simp [radiusPoint,hp,hq])

theorem radius_surjective : Function.Surjective (radiusPoint a) := by
  intro z
  by_cases e : z.val = 0
  · exact ⟨(0,1),Subtype.ext (by simp [radiusPoint,e])⟩
  have nz := norm_ne_zero_iff.mpr e
  have le : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  let u : ↥(Metric.sphere (0 : E) 1) := ⟨‖z.val‖⁻¹ • z.val,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ nz]⟩
  let r : I := ⟨1-‖z.val‖,sub_nonneg.mpr le,sub_le_self _ (norm_nonneg _)⟩
  refine ⟨(a.symm u,r),Subtype.ext ?_⟩
  change (1-(1-‖z.val‖)) • (a (a.symm u)).val = z.val
  rw [a.apply_symm_apply,sub_sub_cancel]
  exact smul_inv_smul₀ nz z.val

end

theorem diskPoint_spans : IsSpanningDisk diskBoundary diskPoint :=
  radius_spans (E := ℂ) angleMap

theorem diskPoint_surjective : Function.Surjective diskPoint :=
  radius_surjective (E := ℂ) angleMap

/-- Equal fibers let a map descend to an embedding of the compact image. -/
theorem embed_image {A B X : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace X] [T2Space X]
    (p : C(A,B)) (g : C(A,X)) (sur : Function.Surjective p)
    (eq : ∀ x y, p x = p y ↔ g x = g y) :
    ∃ f : B → X, IsClosedEmbedding f ∧ ∀ x, f (p x) = g x := by
  have q : IsQuotientMap p := IsQuotientMap.of_surjective_continuous sur p.continuous
  have h : Function.FactorsThrough g p := fun x y => (eq x y).mp
  let f := q.lift g h
  have e (x) : f (p x) = g x := DFunLike.congr_fun (q.lift_comp g h) x
  refine ⟨f,f.continuous.isClosedEmbedding ?_,e⟩
  intro x y w
  obtain ⟨s,rfl⟩ := sur x
  obtain ⟨t,rfl⟩ := sur y
  exact (eq s t).mpr ((e s).symm.trans (w.trans (e t)))

theorem IsSpanningDisk.standard_disk {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : 𝕋₁ → X} {D : 𝕋₁ × I → X} (hd : IsSpanningDisk C D) :
    ∃ f : StandardDisk → X, IsClosedEmbedding f ∧ ∀ p, f (diskPoint p) = D p :=
  embed_image ⟨diskPoint,diskPoint_spans.1⟩ ⟨D,hd.1⟩ diskPoint_surjective
    (fun p q => (diskPoint_spans.2.2 p q).trans (hd.2.2 p q).symm)

theorem radial_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : 𝕋₁ ≃ₜ ↥(Metric.sphere (0 : E) 1)) :
    ∃ e : StandardDisk ≃ₜ ↥(Metric.closedBall (0 : E) 1),
      ∀ p, e (diskPoint p) = radiusPoint a p := by
  obtain ⟨f,ef,hf⟩ := (radius_spans a).standard_disk
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨p,rfl⟩ := radius_surjective a z
    exact ⟨_,hf p⟩
  let e := Equiv.ofBijective f ⟨ef.injective,surj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) ef.continuous,hf⟩

end
end WeakSakuma

end

section
/-! ## ImageTower -/

/-!
# The tower of compact images

Each new stage is the compact image of the lifted disk.
-/

namespace WeakSakuma.Tower
open Set Function Topology unitInterval
noncomputable section

variable {D : Type*} [TopologicalSpace D] {A B : Stage D}

/-- Trim a stage to the image of the map. -/
def imageStage (A : Stage D) : Stage D where
  X := range A.f
  f := rangeFactorization A.f
  cf := A.cf.rangeFactorization

def Full (A : Stage D) : Prop := Surjective A.f

theorem imageStage_full (A : Stage D) : Full (imageStage A) :=
  rangeFactorization_surjective

theorem Full.compact [CompactSpace D] (h : Full A) : CompactSpace A.X :=
  ⟨(range_eq_univ.mpr h) ▸ (isCompact_range A.cf)⟩

end
end WeakSakuma.Tower

end

section
/-! ## BitCover -/

/-!
# Double covers from bits on chart overlaps

The cocycle prescribes a translation between the two sheet labels on
each overlap. If no connected double cover exists, the resulting cover
splits. Each half of the splitting selects one label on each chart.
-/

namespace WeakSakuma
open Set Topology Terminal
noncomputable section

variable {X ι : Type} [TopologicalSpace X]

namespace Terminal
variable {I : Type}
/-- This is the conclusion supplied by the absence of a connected
double cover, applied to one transition function at a time. -/
def CoversExact (U : I → Set X) : Prop :=
  ∀ k : I → I → Bit, (∀ i, k i i = 0) →
    (∀ i j l, (U i ∩ U j ∩ U l).Nonempty → k i j + k j l = k i l) →
    ∃ b : I → Bit, ∀ i j, (U i ∩ U j).Nonempty → b i + b j = k i j

end Terminal

namespace BitCover

local instance : TopologicalSpace Bit := ⊥
local instance : DiscreteTopology Bit := ⟨rfl⟩

variable (Z : FiberBundleCore ι X Bit)

theorem haus [T2Space X] : T2Space Z.TotalSpace := by
  have cover : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  constructor
  intro x y ne
  by_cases h : Z.proj x = Z.proj y
  · exact cover.isSeparatedMap x y h ne
  obtain ⟨U,V,u,v,hx,hy,d⟩ := t2_separation h
  exact ⟨_,_,u.preimage cover.continuous,v.preimage cover.continuous,hx,hy,
    disjoint_left.mpr (fun _ h₁ h₂ => disjoint_left.mp d h₁ h₂)⟩

theorem two (x : X) :
    ∃ u v, u ≠ v ∧ Z.proj u = x ∧ Z.proj v = x ∧ ∀ y, Z.proj y = x → y = u ∨ y = v := by
  refine ⟨⟨x,(0 : Bit)⟩,⟨x,(1 : Bit)⟩,?_,rfl,rfl,?_⟩
  · intro h
    exact zero_ne_one (α := Bit) (Bundle.TotalSpace.mk_inj (F := Bit) (E := Z.Fiber) (b := x) |>.mp h)
  rintro ⟨y,b⟩ rfl
  have bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  exact (bits b).imp Bundle.TotalSpace.mk_inj.mpr Bundle.TotalSpace.mk_inj.mpr

/-- A nontrivial clopen partition of the total space. -/
theorem split [T2Space X] [ConnectedSpace X]
    (stop : ∀ p : Tower.ConnectedCover X, ¬ p.Two) :
    ∃ S : Set Z.TotalSpace, IsClopen S ∧ S.Nonempty ∧ Sᶜ.Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  suffices h : ¬ PreconnectedSpace Z.TotalSpace by
    rw [preconnectedSpace_iff_clopen] at h
    push Not at h
    obtain ⟨s,hs,np,nc⟩ := h
    exact ⟨s,hs,np,Set.nonempty_compl.mpr nc⟩
  intro h
  letI : ConnectedSpace Z.TotalSpace := ⟨⟨⟨x,(0 : Bit)⟩⟩⟩
  letI : T2Space Z.TotalSpace := haus Z
  let p : Tower.ConnectedCover X :=
    { E := Z.TotalSpace
      q := Z.proj
      cov := FiberBundle.isCoveringMap
      onto := fun y => ⟨⟨y,(0 : Bit)⟩,rfl⟩
      multi := by
        obtain ⟨u,v,ne,hu,hv,_⟩ := two Z x
        exact fun inj => ne (inj (hu.trans hv.symm)) }
  exact stop p (two Z)

open Filter
/-- Near a missing fiber, both local sections stay outside the clopen
part. Thus its image is closed as well as open. -/
theorem projects [ConnectedSpace X] {S : Set Z.TotalSpace} (cl : IsClopen S) (pos : S.Nonempty) :
    ∀ x, ∃ u ∈ S, Z.proj u = x := by
  suffices h : IsClosed (Z.proj '' S) by
    have eq := IsClopen.eq_univ ⟨h,Z.isOpenMap_proj S cl.isOpen⟩ (pos.image _)
    exact fun x => show x ∈ Z.proj '' S from eq.symm ▸ mem_univ x
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let i := Z.indexAt x
  have base := Z.isOpen_baseSet i |>.mem_nhds (Z.mem_baseSet_at x)
  have outside : ∀ᶠ y in 𝓝 x, ∀ b : Bit, (Z.localTriv i).toOpenPartialHomeomorph.symm (y,b) ∉ S := by
    apply Filter.eventually_all.mpr
    intro b
    have c := (Z.localTriv i).toOpenPartialHomeomorph.symm.continuousAt
      ((Z.mem_localTriv_target i (x,b)).mpr (Z.mem_baseSet_at _))
    have near := c.comp (f := fun y : X => (y,b)) (x := x)
      (continuous_id.prodMk continuous_const).continuousAt
    exact near (cl.isClosed.isOpen_compl.mem_nhds fun h => hx ⟨_,h,rfl⟩)
  filter_upwards [base,outside] with y hy h
  rintro ⟨⟨y,b⟩,hb,rfl⟩
  have e := (Z.localTriv i).toOpenPartialHomeomorph.left_inv
    ((Z.mem_localTriv_source i ⟨y,b⟩).mpr hy)
  exact h ((Z.localTriv i ⟨y,b⟩).2) (e.symm ▸ hb)

/-- A clopen splitting selects exactly one point of each two-point fiber.
The projection is open, so this selection is continuous. -/
theorem has_section [T2Space X] [ConnectedSpace X]
    (stop : ∀ p : Tower.ConnectedCover X, ¬ p.Two) :
    ∃ s : X → Z.TotalSpace, Continuous s ∧ ∀ x, Z.proj (s x) = x := by
  obtain ⟨S,cl,pos,neg⟩ := split Z stop
  choose s hs sec using projects Z cl pos
  have unique {x} {y : Z.TotalSpace} (h : y ∈ S) (e : Z.proj y = x) : s x = y := by
    obtain ⟨z,hz,ez⟩ := projects Z cl.compl neg x
    obtain ⟨u,v,_,_,_,alt⟩ := two Z x
    rcases alt z ez with rfl|rfl
    · exact ((alt _ (sec x)).resolve_left (fun a => hz (a ▸ hs x))).trans
        ((alt _ e).resolve_left (fun a => hz (a ▸ h))).symm
    exact ((alt _ (sec x)).resolve_right (fun a => hz (a ▸ hs x))).trans
      ((alt _ e).resolve_right (fun a => hz (a ▸ h))).symm
  refine ⟨s,continuous_def.mpr ?_,sec⟩
  intro U op
  have eq : s ⁻¹' U = Z.proj '' (S ∩ U) := by
    ext x
    exact ⟨fun h => ⟨s x,⟨hs x,h⟩,sec x⟩,fun ⟨y,⟨hy,hu⟩,e⟩ =>
      show s x ∈ U from (unique hy e).symm ▸ hu⟩
  rw [eq]
  exact Z.isOpenMap_proj _ (cl.isOpen.inter op)

theorem exact_on {Y : Type} [TopologicalSpace Y]
    (sections : ∀ Z : FiberBundleCore ι Y Bit,
      ∃ s : Y → Z.TotalSpace, Continuous s ∧ ∀ y, Z.proj (s y) = y)
    (e : Y → X) (U : ι → Set X) (V : ι → Set Y)
    (op : ∀ i, IsOpen (e ⁻¹' U i)) (cover : ∀ y, ∃ i, e y ∈ U i)
    (sub : ∀ i, V i ⊆ e ⁻¹' U i) (conn : ∀ i, IsPreconnected (V i))
    (meets : ∀ i j, (U i ∩ U j).Nonempty → (V i ∩ V j).Nonempty) :
    CoversExact U := by
  intro k diag cycle
  choose idx mem using cover
  let Z : FiberBundleCore ι Y Bit :=
    { baseSet := fun i => e ⁻¹' U i
      isOpen_baseSet := op
      indexAt := idx
      mem_baseSet_at := mem
      coordChange := fun i j _ v => v + k i j
      coordChange_self := fun i _ _ v => by rw [diag i,add_zero]
      continuousOn_coordChange := fun i j =>
        ((continuous_of_discreteTopology (f := fun v : Bit => v + k i j)).comp
          continuous_snd).continuousOn
      coordChange_comp := fun i j l y hy v => by rw [add_assoc,cycle i j l ⟨e y,hy⟩] }
  obtain ⟨s,cs,sec⟩ := sections Z
  let label (i : ι) (y : Y) := (Z.localTriv i (s y)).2
  have c (i : ι) : ContinuousOn (label i) (V i) := by
    apply ContinuousOn.snd
    refine (Z.localTriv i).toOpenPartialHomeomorph.continuousOn.comp cs.continuousOn ?_
    intro y hy
    apply (Z.mem_localTriv_source i _).mpr
    change Z.proj (s y) ∈ e ⁻¹' U i
    rw [sec]
    exact sub i hy
  have choose_label (i : ι) : ∃ b : Bit, ∀ y ∈ V i, label i y = b := by
    rcases (V i).eq_empty_or_nonempty with h|⟨x,hx⟩
    · exact ⟨0,by simp [h]⟩
    exact ⟨label i x,fun y hy => (conn i).constant (c i) hy hx⟩
  choose b hb using choose_label
  refine ⟨b,fun i j meet => ?_⟩
  obtain ⟨y,hi,hj⟩ := meets i j meet
  have h : (s y).proj ∈ Z.baseSet i ∩ Z.baseSet j := by
    change Z.proj (s y) ∈ e ⁻¹' U i ∩ e ⁻¹' U j
    rw [sec]
    exact ⟨sub i hi,sub j hj⟩
  have eq : label i y + k i j = label j y := Z.coordChange_comp _ i j (s y).proj
    ⟨⟨Z.mem_baseSet_at _,h.1⟩,h.2⟩ (s y).snd
  rw [← hb _ _ hi,← hb _ _ hj,← eq,← add_assoc,ZModModule.add_self,zero_add]

end BitCover

end
end WeakSakuma

end

section
/-! ## Nerve -/

/-!
# From transition bits on vertex stars to exact edge cochains

The nerve conditions concern the geometry of the vertex stars alone.
A pair of distinct stars meets exactly when there is an edge. Every
triple intersection on distinct vertices is witnessed by a triangle
with the three specified edges in some order.
-/

namespace WeakSakuma.Terminal
noncomputable section

variable {X : Type} {I : Type}

namespace Skeleton
variable (S : Skeleton) (U : Fin S.v → Set X)

structure Nerve : Prop where
  distinct : ∀ e, S.left e ≠ S.right e
  unique : ∀ {a b u v}, S.Ends a u v → S.Ends b u v → a = b
  pairs : ∀ u v, (U u ∩ U v).Nonempty ↔ u = v ∨ ∃ a, S.Ends a u v
  triples : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → (U u ∩ U v ∩ U w).Nonempty →
    ∃ a b c t, S.Ends a u v ∧ S.Ends b v w ∧ S.Ends c u w ∧
      [a,b,c].Perm [S.i t,S.j t,S.k t]

/-- Nonedges receive the value zero. Their values never enter an
equation on a nonempty overlap. -/
def transition (x : Vec S.e) (u v : Fin S.v) : Bit := by
  classical
  exact if h : ∃ e, S.Ends e u v then x h.choose else 0

theorem transition_edge (h : S.Nerve U) (x : Vec S.e) {e u v} (he : S.Ends e u v) :
    S.transition x u v = x e := by
  have yes : ∃ a, S.Ends a u v := ⟨e, he⟩
  rw [transition,dif_pos yes,h.unique yes.choose_spec he]

theorem transition_diag (h : S.Nerve U) (x : Vec S.e) (u) :
    S.transition x u u = 0 := by
  have no : ¬ ∃ a, S.Ends a u u := by
    rintro ⟨a, ⟨l,r⟩ | ⟨l,r⟩⟩ <;> exact h.distinct a (l.trans r.symm)
  rw [transition,dif_neg no]

theorem transition_symm (h : S.Nerve U) (x : Vec S.e) (u v)
    (meet : (U u ∩ U v).Nonempty) :
    S.transition x u v = S.transition x v u := by
  rcases (h.pairs u v).mp meet with rfl|⟨e,ends⟩
  · rfl
  have rev : S.Ends e v u := ends.symm
  rw [S.transition_edge U h x ends,S.transition_edge U h x rev]

theorem transition_triangle (h : S.Nerve U) {x : Vec S.e}
    (cocycle : ∀ t, x (S.i t) + x (S.j t) + x (S.k t) = 0)
    (u v w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    S.transition x u v + S.transition x v w = S.transition x u w := by
  by_cases uv : u = v
  · subst v
    rw [S.transition_diag U h, zero_add]
  by_cases vw : v = w
  · subst w
    rw [S.transition_diag U h, add_zero]
  by_cases uw : u = w
  · subst w
    obtain ⟨p,hp,_⟩ := meet
    rw [S.transition_symm U h x u v ⟨p,hp⟩, ZModModule.add_self, S.transition_diag U h]
  obtain ⟨a,b,c,t,ab,bc,ac,perm⟩ := h.triples u v w uv vw uw meet
  rw [S.transition_edge U h x ab, S.transition_edge U h x bc, S.transition_edge U h x ac]
  have eq : x a + x b + x c = x (S.i t) + x (S.j t) + x (S.k t) := by
    simpa [add_assoc] using (perm.map x).sum_eq
  exact (eq_neg_of_add_eq_zero_left (eq.trans (cocycle t))).trans (ZMod.neg_eq_self_mod_two _)

/-- No linear-algebraic exactness of the triangulation is assumed. -/
theorem nerve_exact (h : S.Nerve U) (exactness : CoversExact U) : S.AllExact := by
  intro x cocycle
  obtain ⟨b,labels⟩ := exactness (S.transition x) (S.transition_diag U h x)
    (S.transition_triangle U h cocycle)
  refine ⟨b,?_⟩
  intro e
  have ends : S.Ends e (S.left e) (S.right e) := Or.inl ⟨rfl,rfl⟩
  have overlap := (h.pairs _ _).mpr (Or.inr ⟨e,ends⟩)
  exact (labels _ _ overlap).trans (S.transition_edge U h x ends)

end Skeleton

end
end WeakSakuma.Terminal

end

section
/-! ## Circle -/

/-!
# Winding of circle-valued loops

We use the quotient by the period one. A lift may start over any representative
of the basepoint. Its displacement is independent of this choice.
-/

namespace WeakSakuma
open unitInterval

/-- The endpoint displacement of a lifted circle loop is an integer. -/
theorem circle_lift_integer {a : I → ℝ}
    (e : (a 1 : AddCircle (1 : ℝ)) = (a 0 : AddCircle (1 : ℝ))) :
    ∃ n : ℤ, a 1 = a 0 + n := by
  have hz : ((a 1 - a 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, e, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  rw [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, sub_eq_iff_eq_add'.mp hn.symm⟩

/-- The difference between two lifts of the same path is constant. -/
theorem circle_lift_delta {a b : I → ℝ} (ca : Continuous a) (cb : Continuous b)
    (e : ∀ t, (a t : AddCircle (1 : ℝ)) = (b t : AddCircle (1 : ℝ))) :
    a 1 - a 0 = b 1 - b 0 := by
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  refine (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
    (g := fun t => a t - b t) (ca.sub cb) ?_ 1 0
  intro s t
  rw [AddCircle.coe_sub, AddCircle.coe_sub, e s, e t, sub_self, sub_self]

theorem real_lift {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
    (g : X → T) (cg : Continuous g) :
    ∃ a : X → ℝ, Continuous a ∧ ∀ x, modOne (a x) = g x :=
  Tower.contractible_lift (AddCircle.isCoveringMap_coe (1:ℝ))
    QuotientAddGroup.mk_surjective g cg

scoped instance interval_contractible : ContractibleSpace I :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩

/-- The winding number of a loop is the integral displacement of any lift. -/
theorem circle_lift (u : I → AddCircle (1 : ℝ)) (c : Continuous u) (e : u 1 = u 0) :
    ∃ (a : I → ℝ) (n : ℤ), Continuous a ∧
      (∀ t, (a t : AddCircle (1 : ℝ)) = u t) ∧ a 1 = a 0 + n := by
  obtain ⟨a, ca, ha⟩ := real_lift u c
  obtain ⟨n, hn⟩ := circle_lift_integer (a := a) ((ha 1).trans (e.trans (ha 0).symm))
  exact ⟨a, n, ca, ha, hn⟩

end WeakSakuma

end

section
/-! ## FiniteDisk -/

/-!
# Removing a point from a filling relative to its boundary

The square and the round disk use the same description of a contraction.
In dimension at least three a translated finite affine approximation of
the square misses the point. Use the approximation only near that point.
-/

namespace WeakSakuma
open Set Topology
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Identifying the seam and collapsing the last circle are exactly
the identifications needed for the homotopy to descend to the disk. -/
theorem fills_disk {X : Type*} [TopologicalSpace X] {u : I → X}
    (a : T ≃ₜ ↥(Metric.sphere (0 : E) 1)) :
    Fills u ↔ ∃ G : C(↥(Metric.closedBall (0 : E) 1),X),
      ∀ t : I, G (radiusPoint a (modOne t.val,0)) = u t := by
  let P : C(I × I, ↥(Metric.closedBall (0 : E) 1)) :=
    ⟨fun z => radiusPoint a (modOne z.2.val,z.1),
     (radius_spans a).1.comp ((modOne_cont.comp continuous_snd.subtype_val).prodMk continuous_fst)⟩
  constructor
  · rintro ⟨H,c,z,o,e⟩
    have onto : Function.Surjective P := by
      intro x
      obtain ⟨⟨s,r⟩,rfl⟩ := radius_surjective a x
      obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico s
      exact ⟨(r,⟨t,ht.1,ht.2.le⟩),rfl⟩
    have q : IsQuotientMap P := IsQuotientMap.of_surjective_continuous onto P.continuous
    let B : C(I × I,X) := ⟨H,c⟩
    have fact : Function.FactorsThrough B P := by
      rintro ⟨s,t⟩ ⟨r,v⟩ h
      rcases ((radius_spans a).2.2 (modOne t.val,s) (modOne v.val,r)).mp h with h | ⟨hs,hr⟩
      · obtain ⟨eq,rfl⟩ := Prod.mk.inj h
        let f (x : ℝ) := H (s,projIcc 0 1 zero_le_one x)
        have ends : f 0 = f 1 := by simpa [f] using e s
        have at_t (b : I) : AddCircle.liftIco 1 0 f (modOne b.val) = H (s,b) := by
          rw [modOne,liftIcc_val ends b.property]
          unfold f
          rw [projIcc_of_mem _ b.property]
        exact (at_t t).symm.trans ((congrArg (AddCircle.liftIco 1 0 f) eq).trans (at_t v))
      · change s = 1 at hs
        change r = 1 at hr
        subst s r
        exact (o t).trans (o v).symm
    exact ⟨q.lift B fact,fun t => (DFunLike.congr_fun (q.lift_comp B fact) (0,t)).trans (z t)⟩
  · rintro ⟨G,bd⟩
    refine ⟨G ∘ P,G.continuous.comp P.continuous,bd,fun t => congrArg G ?_,fun s => congrArg G ?_⟩
    · exact ((radius_spans a).2.2 _ _).mpr (Or.inr ⟨rfl,rfl⟩)
    · exact congrArg (fun y => radiusPoint a (y,s))
        (modOne_zero.trans (AddCircle.coe_period _).symm)

/-- The straight interpolation stays inside the same ball. -/
theorem segment_near (x y : E) (t : I) :
    dist (x + (1 - t.val) • (y - x)) x ≤ dist y x := by
  rw [add_comm,dist_add_self_left,norm_smul_of_nonneg (sub_nonneg.mpr t.property.2),← dist_eq_norm]
  exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ t.property.1)

/-- An exact boundary loop that avoids the point still fills after
puncturing its open ambient set. -/
theorem Fills.avoid_point (dim : 3 ≤ Module.finrank ℝ E)
    {U : Set E} (openU : IsOpen U) {f : I → U} (h : Fills f)
    (p : E) (miss : ∀ t, (f t).val ≠ p) :
    Fills (fun t => (⟨(f t).val, (f t).property, miss t⟩ : ↥(U \ {p}))) := by
  let B := Metric.closedBall (0 : ℝ × ℝ) 1
  obtain ⟨G,bd⟩ := (fills_disk square).mp h
  let y (x : ↥B) := (G x).val
  have cy : Continuous y := G.continuous.subtype_val
  obtain ⟨r,hr,safe⟩ := (isCompact_range cy).exists_thickening_subset_open openU
    (range_subset_iff.mpr fun x => (G x).property)
  have c : Continuous f := by
    obtain ⟨H,c,z,_,_⟩ := h
    rw [← funext z]
    exact c.comp (continuous_const.prodMk continuous_id)
  have k := (isCompact_range c.subtype_val).isClosed
  have m : p ∉ range (fun t => (f t).val) := by rintro ⟨t,e⟩; exact miss t e
  obtain ⟨s,hs,clear⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (k.isOpen_compl.mem_nhds m)
  -- Leave the boundary fixed. Within the closed ball use the full perturbation.
  obtain ⟨w,z,o,b⟩ := exists_continuous_zero_one_of_isClosed k Metric.isClosed_closedBall
    (disjoint_left.mpr (fun _ i j => clear j i))
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos ((by decide : 0 < 3).trans_le dim)
  obtain ⟨A,ca,_,rank,ap⟩ := Tame.plane_finite_approx ((by decide : 2 ≤ 3).trans dim)
    (isCompact_closedBall (0 : ℝ × ℝ) 1)
    (⟨fun x => y x - p,cy.sub continuous_const⟩ : C(↥B,E)) (lt_min hr hs)
  let V (x : ↥B) := y x + w (y x) • (A x.val - (y x - p))
  have cv : Continuous V := cy.add ((w.continuous.comp cy).smul
    ((ca.comp continuous_subtype_val).sub (cy.sub continuous_const)))
  have mem (x : ↥B) : V x ∈ U \ {p} := by
    have l : dist (V x) (y x) < min r s := by
      dsimp only [V]
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (b _).1,← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg (b _).2).trans_lt (ap x)
    refine ⟨safe (Metric.mem_thickening_iff.mpr ⟨_,mem_range_self x,(lt_min_iff.mp l).1⟩),?_⟩
    intro e
    have near : y x ∈ Metric.closedBall p s :=
      (dist_comm (y x) p).trans_le ((show V x = p from e) ▸ (lt_min_iff.mp l).2.le)
    have a : w (y x) = 1 := o near
    change V x = p at e
    dsimp only [V] at e
    rw [a,one_smul,sub_sub_eq_add_sub,add_sub_cancel,add_eq_right] at e
    exact (show 2 < Module.finrank ℝ E from dim).ne' (rank _ e)
  refine (fills_disk square).mpr ⟨⟨fun x => ⟨_,mem x⟩,cv.subtype_mk _⟩,fun t => Subtype.ext ?_⟩
  change V (radiusPoint square (modOne t.val,0)) = (f t).val
  have a : w (f t).val = 0 := z (mem_range_self t)
  simp only [V,y,bd,a,zero_smul,add_zero]

end WeakSakuma

end

section
/-! ## Combine -/

/-!
# Turning any finite signed family into one slope

First move each loop to its linear representative by a free homotopy.
This puts all loops at a common base point. Concatenation then adds the
two integer coordinates, even for loops with opposite orientations.
-/
namespace WeakSakuma
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f : Tor → X}

theorem fill_standard (cf : Continuous f) {a b : I → ℝ} {n m : ℤ}
    (ca : Continuous a) (cb : Continuous b)
    (na : a 1 = a 0 + n) (mb : b 1 = b 0 + m) (h : Fills (f ∘ liftPair a b)) :
    Fills (f ∘ torusLoop n m) := by
  apply h.of_homotopy (fun z => f (modOne (interp a n z),modOne (interp b m z)))
  · exact cf.comp ((modOne_cont.comp (interp_cont ca n)).prodMk
      (modOne_cont.comp (interp_cont cb m)))
  · intro t
    simp [interp,liftPair]
  · intro t
    simp [interp,torusLoop]
  · intro s
    rw [interp_closed na s,interp_closed mb s]

theorem fill_constant (x : X) : Fills (fun _ : I => x) :=
  ⟨fun _ => x,continuous_const,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem fill_concat {x : X} {p q : Path x x} (hp : Fills p) (hq : Fills q) :
    Fills (p.trans q) := by
  have both := ((fills_iff p).mp hp).hcomp ((fills_iff q).mp hq)
  rw [Path.refl_trans_refl] at both
  exact (fills_iff _).mpr both

theorem fill_sum (cf : Continuous f) {n m k l : ℤ}
    (h : Fills (f ∘ torusLoop n m)) (g : Fills (f ∘ torusLoop k l)) :
    Fills (f ∘ torusLoop (n+k) (m+l)) := by
  have both := fill_concat (p := canonical cf n m) (q := canonical cf k l) h g
  rw [canonical_concat] at both
  exact fill_standard cf (brokenSeg_cont n k) (brokenSeg_cont m l)
    (brokenSeg_diff n k) (brokenSeg_diff m l) both

theorem fill_list (cf : Continuous f) (ns : List ℤ)
    (h : ∀ n ∈ ns, ∃ m, Fills (f ∘ torusLoop n m)) :
    ∃ m, Fills (f ∘ torusLoop ns.sum m) := by
  induction ns with
  | nil =>
    refine ⟨0,?_⟩
    have eq : (f ∘ torusLoop ([] : List ℤ).sum 0) = fun _ => f (0,0) := by
      funext t
      simp [torusLoop]
    rw [eq]
    exact fill_constant _
  | cons a ns ih =>
    obtain ⟨m,hm⟩ := h a (List.mem_cons_self ..)
    obtain ⟨l,hl⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    exact ⟨m+l, by rw [List.sum_cons]; exact fill_sum cf hm hl⟩

end
end WeakSakuma

end

section
/-! ## Push -/

/-!
# Pushing the exterior away from the closed tube

For a positive radius r use max (1+t) r. The zero slice retracts
the complement of the core onto the exterior. The same family,
restricted to the exterior, moves it off the closed tube for t > 0.
-/
namespace WeakSakuma.Radial
open Set Function Topology
open scoped unitInterval
noncomputable section

def DoubleTube : Set Domain := {p | ‖p.2‖ ≤ 2}
def OpenDouble : Set Domain := {p | ‖p.2‖ < 2}

variable {X : Type*}

theorem compact_double : IsCompact DoubleTube := by
  have eq : DoubleTube = (univ : Set (AddCircle (1 : ℝ))) ×ˢ Metric.closedBall (0 : ℝ × ℝ) 2 := by
    ext p
    simp [DoubleTube, Metric.mem_closedBall]
  rw [eq]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem unit_inj (F : Domain → X) (hi : Set.InjOn F DoubleTube) : Set.InjOn F Tube :=
  hi.mono (fun _ h => (show ‖_‖ ≤ (1 : ℝ) from h).trans one_lt_two.le)

theorem unit_open [TopologicalSpace X] [T2Space X] (F : Domain → X)
    (hc : Continuous F) (hi : Set.InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble)) :
    IsOpen (F '' OpenTube) := by
  let S := DoubleTube ∩ {p : Domain | 1 ≤ ‖p.2‖}
  have cs : IsCompact S :=
    compact_double.inter_right (isClosed_le continuous_const continuous_snd.norm)
  have eq : F '' OpenTube = (F '' OpenDouble) ∩ (F '' S)ᶜ := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hp2 := (show ‖p.2‖ < 1 from hp).trans one_lt_two
      refine ⟨⟨p,hp2,rfl⟩,?_⟩
      rintro ⟨q,⟨hq,hq1⟩,e⟩
      exact (not_le.mpr (show ‖p.2‖ < 1 from hp))
        (by rw [← hi hq hp2.le e]; exact hq1)
    · rintro ⟨⟨p,hp,rfl⟩,h⟩
      exact ⟨p,show ‖p.2‖ < 1 from lt_of_not_ge fun le => h ⟨p,⟨(show ‖p.2‖ < 2 from hp).le,le⟩,rfl⟩,rfl⟩
  rw [eq]
  exact ho.inter (cs.image hc).isClosed.isOpen_compl

def inflate (t : I) (p : Domain) : Domain :=
  (p.1,(max (1 + t.val) ‖p.2‖ / ‖p.2‖) • p.2)

variable [TopologicalSpace X] [T2Space X]

theorem radial_motion (F : Domain → X) (hc : Continuous F) (hi : Set.InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    ∃ r : ↥((core F)ᶜ) → exterior F, Continuous r ∧
      (∀ x p, x.val = F p → p ∈ Tube → (r x).val = F (p.1,‖p.2‖⁻¹ • p.2)) ∧
      ∃ H : I × exterior F → X, Continuous H ∧ (∀ x, H (0,x) = x.val) ∧
        ∀ t : I, 0 < t.val → ∀ x, H (t,x) ∉ F '' Tube := by
  classical
  letI : CompactSpace DoubleTube := isCompact_iff_compactSpace.mp compact_double
  letI : Nonempty DoubleTube := ⟨⟨(0,0), by simp [DoubleTube]⟩⟩
  let G : DoubleTube → X := fun p => F p.val
  have inj : Injective G := fun p q e => Subtype.ext (hi p.property q.property e)
  have cg : Continuous G := hc.comp continuous_subtype_val
  have emb := cg.isClosedEmbedding inj
  let j : I × ↥((core F)ᶜ) → X := fun x => x.2.val
  have cj : Continuous j := continuous_snd.subtype_val
  let U := j ⁻¹' (F '' DoubleTube)
  let E := j ⁻¹' (F '' OpenDouble)ᶜ
  have cu : IsClosed U := (compact_double.image hc).isClosed.preimage cj
  have ce : IsClosed E := ho.isClosed_compl.preimage cj
  have cover : U ∪ E = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : j x ∈ F '' OpenDouble
    · obtain ⟨p,hp,eq⟩ := hx
      exact Or.inl ⟨p,(show ‖p.2‖ < 2 from hp).le,eq⟩
    exact Or.inr hx
  let g : I × ↥((core F)ᶜ) → DoubleTube := fun x => invFun G (j x)
  have back (x : I × ↥((core F)ᶜ)) (hx : x ∈ U) : G (g x) = j x := by
    obtain ⟨p,hp,eq⟩ := hx
    have ep : G ⟨p,hp⟩ = j x := eq
    change G (invFun G (j x)) = j x
    rw [← ep, leftInverse_invFun inj _]
  have cginv : ContinuousOn g U := by
    apply emb.isEmbedding.isInducing.continuousOn_iff.mpr
    exact cj.continuousOn.congr (fun x hx => back x hx)
  let f : I × ↥((core F)ᶜ) → Domain := fun x => (g x).val
  have cf : ContinuousOn f U := continuous_subtype_val.comp_continuousOn cginv
  have pos (x) (hx : x ∈ U) : 0 < ‖(f x).2‖ :=
    norm_pos_iff.mpr (fun zero => x.2.property ⟨f x,zero,back x hx⟩)
  have high (x) : ‖(f x).2‖ ≤ 2 := (g x).property
  have cp : ContinuousOn (fun x => F (inflate x.1 (f x))) U := by
    apply hc.comp_continuousOn
    have ct : ContinuousOn (fun x : I × ↥((core F)ᶜ) => 1 + x.1.val) U := by fun_prop
    exact cf.fst.prodMk (((ct.sup cf.snd.norm).div cf.snd.norm
      (fun x hx => (pos x hx).ne')).smul cf.snd)
  let H : I × ↥((core F)ᶜ) → X := fun x => if x ∈ U then F (inflate x.1 (f x)) else j x
  have fixed (x) (m : x ∈ U) (le : 1 + x.1.val ≤ ‖(f x).2‖) : H x = j x := by
    simp only [H, ite_eq_left m,inflate,max_eq_right le,
      div_self (pos x m).ne',one_smul,Prod.mk.eta]
    exact back x m
  have outside (x) (hx : x ∈ E) : H x = j x := by
    by_cases m : x ∈ U
    · apply fixed x m
      have le : 2 ≤ ‖(f x).2‖ := le_of_not_gt fun lt => hx ⟨f x,lt,back x m⟩
      linarith [x.1.property.2]
    exact ite_eq_right m
  have ch : Continuous H := by
    apply continuousOn_univ.mp
    rw [← cover]
    exact (cp.congr (g := H) (fun _ hx => ite_eq_left hx)).union_of_isClosed
      (cj.continuousOn.congr outside) cu ce
  have clear (x) (p) (hp : p ∈ Tube) (e : F p = H x) : 1 + x.1.val ≤ ‖p.2‖ := by
    have hp2 : p ∈ DoubleTube := (show ‖p.2‖ ≤ 1 from hp).trans one_lt_two.le
    by_cases m : x ∈ U
    · have h := pos x m
      have norm : ‖(inflate x.1 (f x)).2‖ = max (1+x.1.val) ‖(f x).2‖ := by
        rw [inflate,norm_smul_of_nonneg (by positivity),div_mul_cancel₀ _ h.ne']
      have ok : inflate x.1 (f x) ∈ DoubleTube := norm.le.trans
        (max_le (by linarith [x.1.property.2]) (high _))
      rw [hi hp2 ok (e.trans (ite_eq_left m)),norm]
      exact le_max_left _ _
    exact (m ⟨p,hp2,e.trans (ite_eq_right m)⟩).elim
  have into (x) : H (0,x) ∈ exterior F := by
    rintro ⟨p,hp,e⟩
    exact (show ‖p.2‖ < 1 from hp).not_ge (by simpa using clear (0,x) p (show ‖p.2‖ < 1 from hp).le e)
  let i : exterior F → ↥((core F)ᶜ) := Set.inclusion (exterior_subset F)
  refine ⟨fun x => ⟨H (0,x),into x⟩,(ch.comp (continuous_const.prodMk continuous_id)).subtype_mk _,
    ?_,fun x => H (x.1,i x.2),ch.comp (continuous_fst.prodMk
    (continuous_snd.subtype_val.subtype_mk _)),?_,?_⟩
  · intro x p e hp
    have hp2 : p ∈ DoubleTube := (show ‖p.2‖ ≤ 1 from hp).trans one_lt_two.le
    have eq : f (0,x) = p := by
      change (invFun G x.val).val = p
      rw [e]
      exact congrArg Subtype.val (leftInverse_invFun inj (⟨p,hp2⟩ : DoubleTube))
    have mem : (0,x) ∈ U := ⟨p,hp2,e.symm⟩
    simp [H,mem,eq,inflate,max_eq_left (show ‖p.2‖ ≤ 1 from hp)]
  · intro x
    by_cases m : (0,i x) ∈ U
    · exact fixed _ m (by simpa using (show 1 ≤ ‖(f (0,i x)).2‖ from
        le_of_not_gt fun lt => x.property ⟨_,lt,back _ m⟩))
    exact ite_eq_right m
  rintro t ht x ⟨p,hp,e⟩
  exact (lt_add_of_pos_right 1 ht).not_ge ((clear (t,i x) p hp e).trans hp)

end
end WeakSakuma.Radial

end

section
/-! ## Surgery -/

/-!
# Cutting out a nested pair of double circles

We keep the outer annulus of the source disk and the cap inside the
smaller circle. A homeomorphism of the two traces is recovered from
equality of their images and used as the angular parameter of the cap. For a
projected disk whose intersections with its deck translate consist of
the two circles, a single cross-pair suffices to prove that the deck
map exchanges them. This treats a clean nested pair topologically.
-/

namespace WeakSakuma
open Set Topology Function
open scoped unitInterval
noncomputable section
local notation "𝕋₁" => AddCircle (1 : ℝ)

variable {X : Type*} [TopologicalSpace X]

namespace Crossing
def lo (t : I) : I :=
  ⟨t.val/2,div_nonneg t.property.1 zero_le_two,(half_le_self t.property.1).trans t.property.2⟩

def hi (t : I) : I :=
  ⟨(1+t.val)/2,div_nonneg (add_nonneg zero_le_one t.property.1) zero_le_two,
    (div_le_iff₀ two_pos).mpr (by rw [one_mul,← one_add_one_eq_two]; exact add_le_add le_rfl t.property.2)⟩

theorem hi_one : hi 1 = 1 := Subtype.ext (add_self_div_two (1:ℝ))

end Crossing
open Crossing

/-- Glue an annulus to a disk along the annulus's last circle.
Disjointness is needed only for positive disk heights. -/
theorem glue_annulus {A D : 𝕋₁ × I → X}
    (ha : IsEmbedding A) (hd : IsSpanningDisk (fun s => A (s,1)) D)
    (out : ∀ s (r : I), r ≠ 0 → D (s,r) ∉ range A) :
    ∃ E, IsSpanningDisk (fun s => A (s,0)) E ∧ range E = range A ∪ range D := by
  let P (s : 𝕋₁) : Path (A (s,0)) (A (s,1)) :=
    ⟨⟨fun r => A (s,r),ha.continuous.comp (continuous_const.prodMk continuous_id)⟩,rfl,rfl⟩
  let Q (s : 𝕋₁) : Path (A (s,1)) (D (s,1)) :=
    ⟨⟨fun r => D (s,r),hd.1.comp (continuous_const.prodMk continuous_id)⟩,hd.2.1 s,rfl⟩
  let E (p : 𝕋₁ × I) := ((P p.1).trans (Q p.1)) p.2
  have ce : Continuous E := Path.trans_continuous_family P ha.continuous Q hd.1
  have part (p : 𝕋₁ × I) :
      (∃ r : I, p.2 = lo r ∧ E p = A (p.1,r)) ∨
      (∃ r : I, p.2 = hi r ∧ r ≠ 0 ∧ E p = D (p.1,r)) := by
    unfold E
    rw [Path.trans_apply]
    split_ifs with h
    · exact Or.inl ⟨_,Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero).symm,rfl⟩
    refine Or.inr ⟨_,Subtype.ext ?_,?_,rfl⟩
    · change p.2.val = (1+(2*p.2.val-1))/2
      rw [add_sub_cancel,mul_div_cancel_left₀ _ two_ne_zero]
    intro eq
    have bad : 2*p.2.val - 1 = 0 := congrArg Subtype.val eq
    exact h ((le_div_iff₀' two_pos).mpr (sub_eq_zero.mp bad).le)
  refine ⟨E,⟨ce,fun s => ((P s).trans (Q s)).source,?_⟩,?_⟩
  · intro p q
    constructor
    · intro eq
      rcases part p with ⟨r,hr,er⟩ | ⟨r,hr,nr,er⟩ <;>
        rcases part q with ⟨t,ht,et⟩ | ⟨t,ht,nt,et⟩ <;> rw [er,et] at eq
      · obtain ⟨a,b⟩ := Prod.mk.inj (ha.injective eq)
        subst t
        exact Or.inl (Prod.ext a (hr.trans ht.symm))
      · exact (out _ _ nt ⟨_,eq⟩).elim
      · exact (out _ _ nr ⟨_,eq.symm⟩).elim
      rcases (hd.2.2 _ _).mp eq with same | ⟨a,b⟩
      · obtain ⟨a,b⟩ := Prod.mk.inj same
        subst t
        exact Or.inl (Prod.ext a (hr.trans ht.symm))
      exact Or.inr ⟨hr.trans ((congrArg hi a).trans hi_one),ht.trans ((congrArg hi b).trans hi_one)⟩
    rintro (rfl | ⟨hp,hq⟩)
    · rfl
    unfold E
    rw [hp,hq,Path.target,Path.target]
    exact (hd.2.2 _ _).mpr (Or.inr ⟨rfl,rfl⟩)
  have decomp (B : 𝕋₁ × I → X) : range B = ⋃ s, range (fun t => B (s,t)) := by
    ext x
    simp [Prod.exists]
  rw [decomp E,decomp A,decomp D,← iUnion_union_distrib]
  exact iUnion_congr fun s => Path.trans_range (P s) (Q s)

variable [T2Space X]

omit [T2Space X] in
/-- Two parametrizations of the same simple curve determine a
homeomorphism of their parameter circles. -/
theorem trace_matching {u v : 𝕋₁ → X} (hu : IsEmbedding u) (hv : IsEmbedding v)
    (same : range u = range v) : ∃ h : 𝕋₁ ≃ₜ 𝕋₁, ∀ s, v (h s) = u s := by
  let m := hu.toHomeomorph.trans (Homeomorph.setCongr same)
  refine ⟨m.trans hv.toHomeomorph.symm,fun s => ?_⟩
  exact congrArg Subtype.val (hv.toHomeomorph.apply_symm_apply (m s))

theorem boundary_emb : IsEmbedding diskBoundary := by
  have c : Continuous diskBoundary := diskPoint_spans.1.comp
    (continuous_id.prodMk continuous_const)
  refine (c.isClosedEmbedding ?_).isEmbedding
  intro s t e
  rcases (diskPoint_spans.2.2 (s,0) (t,0)).mp e with h | ⟨h,_⟩
  · exact congrArg Prod.fst h
  exact (zero_ne_one (show (0 : I) = 1 from h)).elim

/-- Attach any embedded cap meeting the annulus exactly along the
common simple curve, with no advance choice of matching parameters. -/
theorem splice_cap {A : 𝕋₁ × I → X} {D : StandardDisk → X}
    (a : IsEmbedding A) (d : IsEmbedding D)
    (same : range (fun s => A (s,1)) = range (D ∘ diskBoundary))
    (out : ∀ z : StandardDisk, ‖z.val‖ < 1 → D z ∉ range A) :
    ∃ E : StandardDisk → X, IsClosedEmbedding E ∧
      (∀ s, E (diskBoundary s) = A (s,0)) ∧ range E = range A ∪ range D := by
  have rim : IsEmbedding (fun s => A (s,1)) := by
    have c : Continuous (fun s => A (s,1)) :=
      a.continuous.comp (continuous_id.prodMk continuous_const)
    refine (c.isClosedEmbedding ?_).isEmbedding
    intro s t e
    exact (Prod.mk.inj (a.injective e)).1
  obtain ⟨h,matchH⟩ := trace_matching rim (d.comp boundary_emb) same
  let a' : 𝕋₁ ≃ₜ ↥(Metric.sphere (0 : ℂ) 1) := h.trans angleMap
  let G := D ∘ radiusPoint a'
  have cap : IsSpanningDisk (fun s => A (s,1)) G :=
    ⟨d.continuous.comp (radius_spans a').1,matchH,fun p q =>
      d.injective.eq_iff.trans ((radius_spans a').2.2 p q)⟩
  have clean (s : 𝕋₁) (r : I) (hr : r ≠ 0) : G (s,r) ∉ range A := by
    apply out
    change ‖(diskPoint (h s,r)).val‖ < 1
    rw [diskPoint_norm]
    exact sub_lt_self _ (r.property.1.lt_of_ne (fun e => hr (Subtype.ext e.symm)))
  obtain ⟨H,hH,im⟩ := glue_annulus a cap clean
  obtain ⟨E,he,bd⟩ := hH.standard_disk
  refine ⟨E,he,fun s => (bd (s,0)).trans (hH.2.1 s),?_⟩
  rw [← diskPoint_surjective.range_comp E,show E ∘ diskPoint = H from funext bd,im]
  unfold G
  rw [(radius_surjective a').range_comp]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

omit [T2Space X] in
/-- The other point of a two-point fiber varies continuously. To test
whether the mate lies in a prescribed open set, separate the two points
upstairs and use openness of the projection. -/
theorem double_deck {q : Y → X} (cov : IsCoveringMap q)
    (two : ∀ x, ∃! y, x ≠ y ∧ q x = q y) :
    ∃ τ : Y ≃ₜ Y, Involutive τ ∧ (∀ y, τ y ≠ y) ∧
      ∀ x y, q x = q y ↔ x = y ∨ τ x = y := by
  let t (x : Y) := (two x).exists.choose
  have prop (x : Y) : x ≠ t x ∧ q x = q (t x) := (two x).exists.choose_spec
  have other (x y : Y) (ne : x ≠ y) (eq : q x = q y) : t x = y :=
    (two x).unique (prop x) ⟨ne,eq⟩
  have inv : Involutive t := fun x => other _ _ (prop x).1.symm (prop x).2.symm
  have cont : Continuous t := by
    rw [continuous_def]
    intro U hu
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨W,V,hw,hv,xw,txv,apart⟩ := t2_separation (prop x).1
    refine ⟨W ∩ q ⁻¹' (q '' (V ∩ U)),?_,
      hw.inter ((cov.isOpenMap _ (hv.inter hu)).preimage cov.continuous),
      xw, t x, ⟨txv,hx⟩,(prop x).2.symm⟩
    rintro y ⟨yw,z,⟨zv,zu⟩,ez⟩
    have ne : y ≠ z := fun e => Set.disjoint_left.mp apart yw (e.symm ▸ zv)
    rw [mem_preimage,other y z ne ez.symm]
    exact zu
  let τ : Y ≃ₜ Y := ⟨⟨t,t,inv,inv⟩,cont,cont⟩
  refine ⟨τ,inv,fun x => (prop x).1.symm,?_⟩
  intro x y
  constructor
  · intro e
    exact or_iff_not_imp_left.mpr (fun ne => other x y ne e)
  rintro (rfl | rfl)
  · rfl
  exact (prop x).2

end
end WeakSakuma

end

section
/-! ## Barycentric -/

/-!
# A compact neighborhood of a full subcomplex

Use geometric realizations in standard barycentric coordinates. In a finite
complex K, the full subcomplex on S consists of the points supported in S.
The block of points of mass at least one half on S strongly deformation
retracts onto this subcomplex. No manifold property of K or its block is
asserted here.
-/

namespace WeakSakuma.Tower
open Set Function Topology unitInterval
noncomputable section

/-- A finite geometric complex in standard barycentric coordinates,
described by closure under passage to points of the same simplex. -/
structure Complex (V : Type) [Fintype V] where
  points : Set (V → ℝ)
  nonneg : ∀ x ∈ points, ∀ i, 0 ≤ x i
  total : ∀ x ∈ points, ∑ i, x i = 1
  face : ∀ x ∈ points, ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i = 1) →
    (∀ i, x i = 0 → y i = 0) → y ∈ points

namespace Complex

variable {V : Type} [Fintype V] (K : Complex V) (S : Finset V)

def mass (S : Finset V) (x : V → ℝ) : ℝ := ∑ i ∈ S, x i

def core : Set (V → ℝ) := K.points ∩ {x | ∀ i ∉ S, x i = 0}

def vertex [DecidableEq V] (i j : V) : ℝ := if j = i then 1 else 0

omit [Fintype V] in
theorem vertex_nonneg [DecidableEq V] (i j : V) : 0 ≤ vertex i j := by
  unfold vertex
  split <;> norm_num

theorem vertex_mass [DecidableEq V] (i : V) : ∑ j, vertex i j = 1 := by simp [vertex]

theorem vertex_mem [DecidableEq V] {x : V → ℝ} (hx : x ∈ K.points) {i : V} (hi : x i ≠ 0) :
    vertex i ∈ K.points :=
  K.face _ hx _ (vertex_nonneg _) (vertex_mass _)
    (fun j h => ite_eq_right (fun e : j = i => hi (e ▸ h)))

theorem from_all_but_one {K : Complex V} (x y : ↥K.points) (i : V)
    (same : ∀ j, j ≠ i → x.val j = y.val j) : x = y := by
  ext j
  by_cases e : j = i
  · subst j
    apply sub_eq_zero.mp
    rw [← Fintype.sum_eq_single i (f := fun k => x.val k - y.val k)
      (fun k n => sub_eq_zero.mpr (same k n)), Finset.sum_sub_distrib,
      K.total _ x.property,K.total _ y.property,sub_self]
  exact same j e

/-- Two points on a common face can be joined within it. -/
theorem mix {x y z : V → ℝ} (hz : z ∈ K.points) (hx : x ∈ K.points) (hy : y ∈ K.points)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (sub : ∀ i, z i = 0 → (a • x + b • y) i = 0) : a • x + b • y ∈ K.points := by
  refine K.face z hz _ (fun i => ?_) ?_ sub
  · exact add_nonneg (mul_nonneg ha (K.nonneg _ hx i)) (mul_nonneg hb (K.nonneg _ hy i))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,K.total _ hx,K.total _ hy,mul_one,hab]

/-- Every point of a face is approached by points with the full support of the face. -/
theorem near_face {x z : V → ℝ} (hx : x ∈ K.points) (hz : z ∈ K.points)
    (sub : ∀ i, z i = 0 → x i = 0) {U : Set (V → ℝ)} (near : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ∈ K.points ∧ ∀ i, y i = 0 ↔ z i = 0 := by
  have cl : x ∈ closure (openSegment ℝ x z) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨_,hy,a,b,ha,hb,ab,rfl⟩ := (mem_closure_iff_nhds.mp cl) U near
  have off (i) (h : z i = 0) : (a • x + b • z) i = 0 := by simp [h,sub i h]
  refine ⟨_,hy,K.mix hz hx hz ha.le hb.le ab off,fun i => ⟨fun h => ?_,off i⟩⟩
  exact le_antisymm (le_of_not_gt fun p => (add_pos_of_nonneg_of_pos
    (mul_nonneg ha.le (K.nonneg _ hx i)) (mul_pos hb p)).ne' h) (K.nonneg _ hz _)

omit [Fintype V] in
theorem mass_continuous : Continuous (mass S) :=
  continuous_finsetSum _ (fun i _ => continuous_apply i)

theorem mass_one {x : V → ℝ} (h : x ∈ K.core S) : mass S x = 1 :=
  (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => h.2 i hi)).trans (K.total x h.1)

/-- Compactness follows from the finite collection of possible supports. -/
theorem compact : IsCompact K.points := by
  classical
  let faces := {s : Set V // ∃ x ∈ K.points, ∀ i, i ∈ s ↔ x i ≠ 0}
  let F (s : faces) : Set (V → ℝ) :=
    {x | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩ {x | ∑ i, x i = 1} ∩
      ⋂ i ∈ (s.val)ᶜ, {x | x i = 0}
  have eq : K.points = ⋃ s, F s := by
    ext x
    constructor
    · intro hx
      apply mem_iUnion.mpr
      refine ⟨⟨{i | x i ≠ 0},x,hx,fun _ => Iff.rfl⟩,
        ⟨fun i => ⟨K.nonneg x hx i,?_⟩,K.total x hx⟩,?_⟩
      · exact (Finset.single_le_sum (f := x) (fun j _ => K.nonneg x hx j)
          (Finset.mem_univ i)).trans_eq (K.total x hx)
      · exact mem_iInter₂.mpr fun _ hi => not_not.mp hi
    · intro hx
      obtain ⟨s,⟨bound,total⟩,off⟩ := mem_iUnion.mp hx
      obtain ⟨y,hy,supp⟩ := s.property
      exact K.face y hy x (fun i => (bound i).1) total (fun i hi =>
        mem_iInter₂.mp off i (fun h => (supp i).mp h hi))
  rw [eq]
  apply isCompact_iUnion
  intro s
  have closed : IsClosed {x : V → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (mass_continuous Finset.univ) continuous_const
  exact ((isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right closed).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)

theorem core_compact : IsCompact (K.core S) := by
  have eq : K.core S = K.points ∩ ⋂ i ∉ S, {x | x i = 0} := by
    ext
    simp [core]
  rw [eq]
  exact K.compact.inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)

variable [DecidableEq V]

end Complex

end
end WeakSakuma.Tower

end

section
/-! ## TowerProjection -/

/-!
# Projection to the original disk image

Each stage retains its projection to the initial stage.
-/

namespace WeakSakuma.Tower
open Set Function Topology
noncomputable section

variable {D : Type*} [TopologicalSpace D] {A B : Stage D}

structure Projection (A B : Stage D) where
  q : B.X → A.X
  cont : Continuous q
  proj : ∀ x, q (B.f x) = A.f x

namespace Projection

variable (r : Projection A B)

include r in
theorem down {x y : D} (h : B.f x = B.f y) : A.f x = A.f y :=
  (r.proj x).symm.trans ((congrArg r.q h).trans (r.proj y))

end Projection

end
end WeakSakuma.Tower

end

section
/-! ## FixedPoint -/

/-!
# Fixed points of circle maps

Two lifts with distinct integer displacements have difference changing
by at least one full period. The intermediate value theorem then gives
a coincidence in the circle. Comparing with the identity forces every
fixed-point-free circle map to have degree one.
-/

namespace WeakSakuma

section Deck
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PreconnectedSpace E]
  {p : E → X} {d : E → E}

end Deck
end WeakSakuma

end

section
/-! ## Chart -/

/-!
# Using a chart defined only on the closed tube

The extension first clamps the maximum norm of each square fiber to
two. It need only be injective on the original domain. No extension
of the embedding beyond the tube and no existence theorem for a tube
are required here.
-/
namespace WeakSakuma.Radial
open Set Function
noncomputable section

variable {X : Type*} (f : ↥DoubleTube → X)

end
end WeakSakuma.Radial

end

section
/-! ## Exterior -/

/-!
# The signed family forces a simple slope in the exterior

The chart is defined on a circle times a square of radius two. Its
restriction to the square of radius one is the tube under study. X can
be the one-point compactification of three-space. All contractions
take place in the complement of the core, with no initial restriction
on their distance from the core.
-/
namespace WeakSakuma
open Set Topology Radial
noncomputable section

def rim (s : T) : ℝ × ℝ := (square s).val

theorem rim_cont : Continuous rim := square.continuous.subtype_val

@[simp] theorem rim_norm (s : T) : ‖rim s‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right,rim] using (square s).property

theorem rim_inj : Function.Injective rim := fun _ _ h => square.injective (Subtype.ext h)

def angle (v : ℝ × ℝ) (hv : 0 < ‖v‖) : T :=
  square.symm ⟨‖v‖⁻¹ • v,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr hv.le),
      inv_mul_cancel₀ hv.ne']⟩

@[simp] theorem rim_angle (v : ℝ × ℝ) (hv : 0 < ‖v‖) :
    rim (angle v hv) = ‖v‖⁻¹ • v := by simp [rim,angle]

theorem angle_cont {v : I → ℝ × ℝ} (cv : Continuous v) (hv : ∀ t, 0 < ‖v t‖) :
    Continuous (fun t => angle (v t) (hv t)) :=
  square.symm.continuous.comp (((cv.norm.inv₀ (fun t => (hv t).ne')).smul cv).subtype_mk _)

variable {X : Type*} [TopologicalSpace X] {F : Domain → X}

/-- A loop in the punctured product tube. Its exterior contraction is
free, with no base point prescribed. -/
def ExteriorWinding (F : Domain → X) (n : ℤ) : Prop :=
  ∃ (u : I → Domain) (a : I → ℝ), Continuous u ∧ u 1 = u 0 ∧
    (∀ t, 0 < ‖(u t).2‖ ∧ ‖(u t).2‖ ≤ 1) ∧
    Continuous a ∧ (∀ t, modOne (a t) = (u t).1) ∧ a 1 = a 0 + n ∧
    ∃ v : I → ↥((core F)ᶜ), (∀ t, (v t).val = F (u t)) ∧ Fills v

/-- Repetitions of the same loop are allowed. -/
def TotalOne (F : Domain → X) : Prop :=
  ∃ ns : List ℤ, (∀ n ∈ ns, ExteriorWinding F n) ∧ ns.sum = 1

def boundaryMap (hi : InjOn F Tube) (p : Tor) : exterior F :=
  ⟨F (p.1,rim p.2),mem_exterior hi (p := (p.1,rim p.2)) (rim_norm _)⟩

theorem boundary_cont (cf : Continuous F) (hi : InjOn F Tube) :
    Continuous (boundaryMap hi) :=
  (cf.comp (continuous_fst.prodMk (rim_cont.comp continuous_snd))).subtype_mk _

theorem fill_boundary (cf : Continuous F) (hi : InjOn F Tube)
    (r : ↥((core F)ᶜ) → exterior F) (cr : Continuous r)
    (proj : ∀ x p, x.val = F p → p ∈ Tube → (r x).val = F (p.1,‖p.2‖⁻¹ • p.2))
    {n : ℤ} (h : ExteriorWinding F n) :
    ∃ m : ℤ, Fills (boundaryMap hi ∘ torusLoop n m) := by
  obtain ⟨u,a,cu,eu,hu,ca,ha,na,v,hv,fill⟩ := h
  let y (t : I) := angle (u t).2 (hu t).1
  have cy : Continuous y := angle_cont cu.snd (fun t => (hu t).1)
  have ey : y 1 = y 0 := by
    have same : ∀ (x z : Domain) (px : 0 < ‖x.2‖) (pz : 0 < ‖z.2‖),
        x = z → angle x.2 px = angle z.2 pz := by
      rintro x z px pz rfl
      rfl
    exact same _ _ _ _ eu
  obtain ⟨b,m,cb,hb,mb⟩ := circle_lift y cy ey
  refine ⟨m,fill_standard (boundary_cont cf hi) ca cb na mb ?_⟩
  have eq : boundaryMap hi ∘ liftPair a b = r ∘ v := by
    funext t
    apply Subtype.ext
    change F (modOne (a t),rim (modOne (b t))) = (r (v t)).val
    rw [proj (v t) (u t) (hv t) (hu t).2,ha]
    have yy : modOne (b t) = y t := hb t
    rw [yy]
    exact congrArg (fun w => F ((u t).1,w)) (rim_angle _ _)
  rw [eq]
  exact fill.map cr

def slope (F : Domain → X) (m : ℤ) (s : T) := F (s,rim (m • s))

theorem slope_embedding [T2Space X] (cf : Continuous F) (hi : InjOn F Tube) (m : ℤ) :
    IsClosedEmbedding (slope F m) := by
  have cont : Continuous (slope F m) :=
    cf.comp (continuous_id.prodMk (rim_cont.comp (continuous_zsmul m)))
  apply cont.isClosedEmbedding
  intro s t h
  exact congrArg Prod.fst (hi (x₁ := (s,rim (m • s))) (x₂ := (t,rim (m • t)))
    (by simp [Tube]) (by simp [Tube]) h)

end
end WeakSakuma

end

section
/-! ## A proper disk from the signed winding condition -/
namespace WeakSakuma
open Topology Set Radial
noncomputable section
variable {X : Type*} [TopologicalSpace X] {F : Domain → X}

/-- The prescribed slope on the boundary, with the interior disjoint from the tube. -/
structure ProperMap (F : Domain → X) (m : ℤ) (f : StandardDisk → X) : Prop where
  cont : Continuous f
  boundary : ∀ s, f (diskBoundary s) = slope F m s
  proper : ∀ z, ‖z.val‖ < 1 → f z ∉ F '' Tube

/-- Push the filling at its own radial parameter. At the boundary the push is
the identity, and at the center it preserves the collapsed circle. -/
theorem disk_of_total [T2Space X] (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (total : TotalOne F) :
    ∃ m : ℤ, IsClosedEmbedding (slope F m) ∧ ∃ f : StandardDisk → X, ProperMap F m f := by
  obtain ⟨r,cr,proj,H,ch,zero,out⟩ := radial_motion F cf hi ho
  obtain ⟨ns,h,one⟩ := total
  have hu := unit_inj F hi
  obtain ⟨m,fill⟩ := fill_list (boundary_cont cf hu) ns
    (fun n hn => fill_boundary cf hu r cr proj (h n hn))
  rw [one] at fill
  have h : Fills (fun t : I => (boundaryMap hu ∘ twist m) (modOne t.val)) := by
    simpa only [Function.comp_def,torusLoop_unit] using fill
  obtain ⟨G,bd⟩ := (fills_disk (E := ℂ) angleMap).mp h
  let ψ (z : StandardDisk) : I :=
    ⟨1 - ‖z.val‖,sub_nonneg.mpr (mem_closedBall_zero_iff.mp z.property),
      sub_le_self _ (norm_nonneg _)⟩
  have cψ : Continuous ψ := (continuous_const.sub continuous_subtype_val.norm).subtype_mk _
  refine ⟨m,slope_embedding cf hu m,fun z => H (ψ z,G z),
    ch.comp (cψ.prodMk G.continuous),?_,fun z hz => out (ψ z) (sub_pos.mpr hz) _⟩
  intro s
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico s
  have e : ψ (diskBoundary t) = 0 := Subtype.ext (by simp [ψ,diskBoundary])
  rw [e,zero]
  exact congrArg Subtype.val (bd ⟨t,ht.1,ht.2.le⟩)

end
end WeakSakuma

end

section
namespace WeakSakuma
open Set Topology
noncomputable section

theorem disk_contractible : ContractibleSpace StandardDisk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩

end
end WeakSakuma

end

end
end

/-! ## Winding -/
section


@[expose] public section

section
/-! ## Infinity -/

/-!
# Passing from the compactified complement to ordinary space

Choose a chart missing a point of the core. In that chart infinity is a
single point. Use a finite affine approximation close to that point,
leaving the original boundary unchanged. The argument works for every
nonempty compact obstacle in dimension at least three.
-/
namespace WeakSakuma
open Set Topology Radial
open scoped OnePoint
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem fills_off_infinity (dim : 3 ≤ Module.finrank ℝ E)
    {K : Set E} (hc : IsCompact K) (hne : K.Nonempty)
    {v : I → ↥((OnePoint.some '' K)ᶜ)} (hv : Fills v)
    (miss : ∀ t, (v t).val ≠ ∞) :
    ∃ w : I → ↥(Kᶜ), (∀ t, ((w t).val : OnePoint E) = (v t).val) ∧ Fills w := by
  obtain ⟨a,ha⟩ := hne
  let D := ({(a : OnePoint E)}ᶜ : Set (OnePoint E))
  let e : D ≃ₜ E := puncture a
  let U := (fun z => (e.symm z).val) ⁻¹' (OnePoint.some '' K)ᶜ
  have openU : IsOpen U := (hc.image OnePoint.continuous_coe).isClosed.isOpen_compl.preimage
    e.symm.continuous.subtype_val
  let b : ↥((OnePoint.some '' K)ᶜ) → D :=
    fun x => ⟨x.val,fun h => x.property ⟨a,ha,(show x.val = (a : OnePoint E) from h).symm⟩⟩
  have cb : Continuous b := continuous_subtype_val.subtype_mk _
  have mem (x) : e (b x) ∈ U := by
    change (e.symm (e (b x))).val ∈ (OnePoint.some '' K)ᶜ
    rw [e.symm_apply_apply]
    exact x.property
  let j (x) : U := ⟨e (b x),mem x⟩
  have cj : Continuous j := (e.continuous.comp cb).subtype_mk _
  let q : D := ⟨∞,OnePoint.infty_ne_coe a⟩
  let p := e q
  have ne (t) : (j (v t)).val ≠ p :=
    fun eq => miss t (congrArg Subtype.val (e.injective eq))
  let w (t) := (⟨(j (v t)).val,(j (v t)).property,ne t⟩ : ↥(U \ {p}))
  have hw : Fills w := Fills.avoid_point dim openU (hv.map cj) p ne
  have finite (y : ↥(U \ {p})) : (e.symm y.val).val ≠ ∞ := by
    intro h
    have eq : e.symm y.val = q := Subtype.ext h
    exact y.property.2 ((e.apply_symm_apply _).symm.trans (congrArg e eq))
  choose g hg using fun y => OnePoint.ne_infty_iff_exists.mp (finite y)
  have cg : Continuous g := by
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
    rw [show OnePoint.some ∘ g = (fun y => (e.symm y.val).val) from funext hg]
    exact (e.symm.continuous.comp continuous_subtype_val).subtype_val
  have memg (y) : g y ∈ Kᶜ := fun h => y.property.1 ⟨g y,h,hg y⟩
  refine ⟨_,?_,hw.map (cg.subtype_mk memg)⟩
  intro t
  exact (hg (w t)).trans (congrArg Subtype.val (e.symm_apply_apply (b (v t))))

variable {F : Domain → E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem compact_core (cf : Continuous F) : IsCompact (core F) := by
  have eq : core F = range (fun s : T => F (s,0)) := by
    ext x
    constructor
    · rintro ⟨⟨s,w⟩,hw,rfl⟩
      change w = 0 at hw
      exact ⟨s,by rw [hw]⟩
    rintro ⟨s,rfl⟩
    exact ⟨(s,0),rfl,rfl⟩
  rw [eq]
  exact isCompact_range (cf.comp (continuous_id.prodMk continuous_const))

/-- Transfer the given contractions off infinity, then push the resulting
disk into the exterior in ordinary space. -/
theorem winding_one_disk (dim : 3 ≤ Module.finrank ℝ E) (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble)) :
    TotalOne (OnePoint.some ∘ F) → ∃ m : ℤ, IsClosedEmbedding (slope F m) ∧
      ∃ f : StandardDisk → E, ProperMap F m f := by
  rintro ⟨ns,h,one⟩
  refine disk_of_total cf hi ho ⟨ns,?_,one⟩
  intro n hn
  have w := h n hn
  unfold ExteriorWinding at w
  rw [show core (OnePoint.some ∘ F) = OnePoint.some '' core F from
    (image_image (@OnePoint.some E) F {p | p.2 = 0}).symm] at w
  obtain ⟨u,a,cu,eu,hu,ca,ha,na,v,hv,fill⟩ := w
  obtain ⟨v',hv',fill'⟩ := fills_off_infinity dim (compact_core cf)
    ⟨F (0,0),(0,0),rfl,rfl⟩ fill (fun t => by rw [hv]; exact OnePoint.coe_ne_infty _)
  exact ⟨u,a,cu,eu,hu,ca,ha,na,v',fun t => OnePoint.coe_injective ((hv' t).trans (hv t)),fill'⟩

end
end WeakSakuma

end

end
end

/-! ## Exchange -/
section


/-!
# Separating the interior of the disk from its boundary
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem disk_cases (x : StandardDisk) :
    (∃ s, diskBoundary s = x) ∨ ‖x.val‖ < 1 := by
  obtain ⟨⟨s,t⟩,rfl⟩ := diskPoint_surjective x
  by_cases e : t = 0
  · exact .inl ⟨s,by rw [e]; rfl⟩
  right
  rw [diskPoint_norm]
  exact sub_lt_self _ (t.property.1.lt_of_ne (fun h => e (Subtype.ext h.symm)))

end
end WeakSakuma
end
end

/-! ## WeakSakuma -/
section


/-!
# Resolving a disjoint pair in a product neighborhood

Only the geometry of the retained pieces enters the construction. The
deleted parts of the old disk need no regularity. Each new strip spans the
two appropriate midpoint rays in a square transverse to the double curve.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

namespace Crossing

def north (p : T × I) : T × I × I := (p.1,lo p.2,hi p.2)
def east (p : T × I) : T × I × I := (p.1,hi p.2,lo p.2)

theorem lo_strict : StrictMono lo :=
  fun a b e => div_lt_div_of_pos_right (show a.val < b.val from e) two_pos

theorem strips :
    IsEmbedding north ∧ IsEmbedding east ∧ Disjoint (range north) (range east) := by
  have l : Continuous lo := (continuous_subtype_val.div_const (2:ℝ)).subtype_mk _
  have h : Continuous hi :=
    ((continuous_const.add continuous_subtype_val).div_const (2:ℝ)).subtype_mk _
  have c : Continuous north :=
    continuous_fst.prodMk ((l.comp continuous_snd).prodMk (h.comp continuous_snd))
  have emb := (c.isClosedEmbedding (fun _ _ e => Prod.ext (congrArg (@Prod.fst T (I × I)) e)
    (lo_strict.injective (congrArg (fun z => z.2.1) e)))).isEmbedding
  let flip := (Homeomorph.refl T).prodCongr (Homeomorph.prodComm I I)
  refine ⟨emb,flip.isEmbedding.comp emb,?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,eq⟩
  have lt (t : I) : lo t < hi t :=
    div_lt_div_of_pos_right (lt_add_of_pos_left t.val zero_lt_one) two_pos
  have k : (east q).2.2 < (east q).2.1 := lt q.2
  rw [eq] at k
  exact (lt p.2).not_ge k.le

end Crossing
open Crossing

end
end WeakSakuma
end

/-!
# Local Euclidean coordinates along the lifted disk

The projection is locally injective everywhere. Through points of the
original graph there are sections on entire balls. Combining these gives
open coordinate neighborhoods with transition maps equal to the identity.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower
noncomputable section

theorem local_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → Z} (cf : Continuous f) (hf : IsLocallyInjective f)
    (hg : IsLocallyInjective g) : IsLocallyInjective (g ∘ f) := by
  intro x
  obtain ⟨V,op,hv,iv⟩ := hg (f x)
  obtain ⟨U,ou,hu,iu⟩ := hf x
  exact ⟨U ∩ f ⁻¹' V,ou.inter (op.preimage cf),⟨hu,hv⟩,
    fun _ a _ b eq => iu a.1 b.1 (iv a.2 b.2 eq)⟩

/-- A locally injective map with a local section is a local
homeomorphism at the value of that section. -/
theorem chart_at_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (cq : Continuous q) (iq : IsLocallyInjective q)
    {V : Set Y} {s : V → X} (cs : Continuous s) (sec : ∀ y, q (s y) = y.val)
    (y : V) (hy : y.val ∈ interior V) :
    ∃ e : OpenPartialHomeomorph X Y, s y ∈ e.source ∧ q = e := by
  obtain ⟨W,op,mem,inj⟩ := iq (s y)
  let u := extend (fun v : V => v.val) s (fun _ => s y)
  have same (v : V) : u v.val = s v := Subtype.val_injective.extend_apply _ _ _
  have cu : ContinuousOn u V := by
    rw [continuousOn_iff_continuous_restrict,show V.domRestrict u = s from funext same]
    exact cs
  let T := interior V ∩ u ⁻¹' W
  have ot : IsOpen T := (cu.mono interior_subset).isOpen_inter_preimage isOpen_interior op
  have eq (v) (hv : v ∈ T) : q (u v) = v := by
    let w : V := ⟨v,interior_subset hv.1⟩
    exact (congrArg q (same w)).trans (sec w)
  have ht : y.val ∈ T := ⟨hy,by rw [mem_preimage,same]; exact mem⟩
  let e : OpenPartialHomeomorph X Y := {
    toFun := q
    invFun := u
    source := W ∩ q ⁻¹' T
    target := T
    map_source' := fun _ h => h.2
    map_target' := fun v h => ⟨h.2,by rw [mem_preimage,eq v h]; exact h⟩
    left_inv' := fun x h => inj (show u (q x) ∈ W from (show q x ∈ T from h.2).2) h.1 (eq _ h.2)
    right_inv' := fun v h => eq v h
    open_source := op.inter (ot.preimage cq)
    open_target := ot
    continuousOn_toFun := cq.continuousOn
    continuousOn_invFun := cu.mono (fun _ h => interior_subset h.1) }
  exact ⟨e,⟨mem,by rw [mem_preimage,sec]; exact ht⟩,rfl⟩

end
end WeakSakuma
end

/-!
# Signed winding one in three-space

The main theorem is an equivalence. Its right side records a continuous
disk with a protected collar, together with a compact connected space
above any chosen open neighborhood. The projection is locally injective
and gives actual coordinate charts at every point of the lifted disk.
The auxiliary space has no connected double cover.

There is no assertion of an embedded interior in this equivalence.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial
noncomputable section

abbrev R3 := ℝ × ℝ × ℝ

theorem r3_dim : 3 ≤ Module.finrank ℝ R3 := by norm_num [R3]

variable {F : Domain → R3}

end
end WeakSakuma
end
end

/-! ## MultiSurgery -/
section


/-!
# Simultaneous resolution of finitely many paired double circles

Cut every source collar at once. Each retained piece is a disk with
finitely many holes. Each outgoing strip fills one hole at one end and
meets the outside edge of one other piece at the other end. A piece has at most
one incoming strip. Delete all pieces with no incoming strip, recurse
on the remaining ones, then fill every deleted piece with the disks
just constructed. Any cyclic component is left untouched.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

structure DiskFrame (H : Type) where
  body : Set StandardDisk
  closed : IsClosed body
  hole : H → StandardDisk → StandardDisk
  emb : ∀ i, IsEmbedding (hole i)
  sep : ∀ i j, i ≠ j → Disjoint (range (hole i)) (range (hole j))
  cover : ∀ z, z ∈ body ∨ ∃ i, z ∈ range (hole i)
  edge : ∀ i z, hole i z ∈ body ↔ ∃ s, diskBoundary s = z
  outside : ∀ s, diskBoundary s ∈ body

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem no_edge {z : StandardDisk} (h : ‖z.val‖ < 1) (s : T) : diskBoundary s ≠ z := by
  intro eq
  rw [← eq,diskBoundary,diskPoint_norm] at h
  simp at h

namespace DiskFrame
variable {H : Type} [Finite H] (F : DiskFrame H)

/-- Attach independent disks to every hole. No orientation choice for
the inner boundaries is needed here. -/
theorem fill {f : StandardDisk → X} (cf : Continuous f) (inj : InjOn f F.body)
    (g : H → StandardDisk → X) (emb : ∀ i, IsEmbedding (g i))
    (seam : ∀ i s, g i (diskBoundary s) = f (F.hole i (diskBoundary s)))
    (clean : ∀ i z, ‖z.val‖ < 1 → g i z ∉ f '' F.body)
    (dis : ∀ i j, i ≠ j → Disjoint (range (g i)) (range (g j))) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧ EqOn d f F.body ∧
      range d = f '' F.body ∪ ⋃ i, range (g i) := by
  let L (x : H × StandardDisk) := F.hole x.1 x.2
  have il : Injective L := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    by_cases eq : i = j
    · subst j
      exact Prod.ext rfl ((F.emb i).injective e)
    exact (Set.disjoint_left.mp (F.sep i j eq) (mem_range_self x) ⟨y,e.symm⟩).elim
  let d := extend L (fun x => g x.1 x.2) f
  have inside (i : H) (z : StandardDisk) : d (F.hole i z) = g i z :=
    il.extend_apply _ _ (i,z)
  have keep : EqOn d f F.body := by
    intro z hz
    by_cases h : z ∈ range L
    · obtain ⟨⟨i,t⟩,rfl⟩ := h
      obtain ⟨s,rfl⟩ := (F.edge i t).mp hz
      exact (inside i _).trans (seam i s)
    exact extend_apply' _ _ _ h
  have cd : Continuous d := by
    apply continuous_iff_isClosed.mpr
    intro S cl
    have eq : d ⁻¹' S = (F.body ∩ f ⁻¹' S) ∪ ⋃ i, F.hole i '' (g i ⁻¹' S) := by
      ext x
      constructor
      · intro hx
        change d x ∈ S at hx
        rcases F.cover x with h|⟨i,y,rfl⟩
        · exact .inl ⟨h,by rw [mem_preimage,← keep h]; exact hx⟩
        exact .inr (mem_iUnion.mpr ⟨i,y,by rw [mem_preimage,← inside]; exact hx,rfl⟩)
      rintro (⟨h,k⟩|h)
      · rw [mem_preimage,keep h]; exact k
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp h
      rw [mem_preimage,inside]; exact hy
    rw [eq]
    exact (F.closed.inter (cl.preimage cf)).union (isClosed_iUnion_of_finite
      (fun i => (F.emb i).continuous.isClosedMap _ (cl.preimage (emb i).continuous)))
  have unique {x y} (a : x ∈ F.body) (e : d x = d y) : x = y := by
    rw [keep a] at e
    rcases F.cover y with b|⟨i,z,rfl⟩
    · exact inj a b (e.trans (keep b))
    rcases disk_cases z with ⟨s,rfl⟩|hz
    · exact inj a ((F.edge i _).mpr ⟨s,rfl⟩) (e.trans ((inside i _).trans (seam i s)))
    exact (clean i _ hz ⟨_,a,e.trans (inside i _)⟩).elim
  have one : Injective d := by
    intro x y e
    rcases F.cover x with a|⟨i,z,rfl⟩
    · exact unique a e
    rcases F.cover y with b|⟨j,w,rfl⟩
    · exact (unique b e.symm).symm
    rw [inside,inside] at e
    by_cases eq : i = j
    · subst j
      exact congrArg (F.hole i) ((emb i).injective e)
    exact (Set.disjoint_left.mp (dis i j eq) (mem_range_self z) ⟨w,e.symm⟩).elim
  refine ⟨d,cd.isClosedEmbedding one,keep,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rcases F.cover x with a|⟨i,z,rfl⟩
    · exact .inl ⟨x,a,(keep a).symm⟩
    exact .inr (mem_iUnion.mpr ⟨i,z,(inside i _).symm⟩)
  rintro (⟨x,a,rfl⟩|h)
  · exact ⟨x,keep a⟩
  obtain ⟨i,z,rfl⟩ := mem_iUnion.mp h
  exact ⟨_,inside i z⟩

end DiskFrame

/-- The pieces and their attaching strips after reassigning the caps. -/
structure SurgeryData (X : Type*) [TopologicalSpace X] where
  V : Type
  [finite : Fintype V]
  holes : V → Type
  [small : ∀ v, Finite (holes v)]
  frame : ∀ v, DiskFrame (holes v)
  f : V → StandardDisk → X
  cf : ∀ v, Continuous (f v)
  inj : ∀ v, InjOn (f v) (frame v).body
  pairwise : ∀ v w, v ≠ w → Disjoint (f v '' (frame v).body) (f w '' (frame w).body)
  target : (Σ v, holes v) → V
  uniq : Injective target
  strip : (Σ v, holes v) → T × I → X
  emb : ∀ a, IsEmbedding (strip a)
  apart : ∀ a b, a ≠ b → Disjoint (range (strip a)) (range (strip b))
  start : ∀ a s, strip a (s,0) = f a.1 ((frame a.1).hole a.2 (diskBoundary s))
  finish : ∀ a, range (fun s => strip a (s,1)) = range (f (target a) ∘ diskBoundary)
  contact : ∀ a v x, x ∈ range (strip a) → x ∈ f v '' (frame v).body →
    (v = a.1 ∧ ∃ s, strip a (s,0) = x) ∨
    (v = target a ∧ ∃ s, f (target a) (diskBoundary s) = x)

attribute [instance] SurgeryData.finite SurgeryData.small

namespace SurgeryData
variable (G : SurgeryData X)

def Patch (i : G.V) : Set X := G.f i '' (G.frame i).body

def support (S : Set G.V) : Set X :=
  {x | ∃ i ∈ S, x ∈ G.Patch i ∨ ∃ a, x ∈ range (G.strip ⟨i,a⟩)}

def targets (S : Set G.V) : Set G.V :=
  {v | ∃ a, a.1 ∈ S ∧ G.target a = v}

/-- Simultaneously fill the pieces with no incoming strip in a finite
family closed under taking targets. Removing this layer exposes all its
children, since no two strips have the same target. -/
theorem fill (S : Set G.V) (cl : G.targets S ⊆ S) :
    ∃ d : G.V → StandardDisk → X,
      (∀ i ∈ S \ G.targets S, IsClosedEmbedding (d i) ∧
        (∀ s, d i (diskBoundary s) = G.f i (diskBoundary s)) ∧ range (d i) ⊆ G.support S) ∧
      ∀ i ∈ S \ G.targets S, ∀ j ∈ S \ G.targets S, i ≠ j → Disjoint (range (d i)) (range (d j)) := by
  classical
  generalize eq : S.ncard = n
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
  by_cases done : S ⊆ G.targets S
  · exact ⟨G.f,fun _ h => (h.2 (done h.1)).elim,fun _ h => (h.2 (done h.1)).elim⟩
  obtain ⟨i,_,_⟩ := not_subset.mp done
  have : Nonempty (StandardDisk → X) := ⟨G.f i⟩
  let Q := G.targets S
  let R := S \ Q
  have stable : G.targets Q ⊆ Q := by
    rintro _ ⟨a,h,rfl⟩
    exact ⟨a,cl h,rfl⟩
  obtain ⟨d,cap,apart⟩ := ih _ ((ncard_lt_ncard ⟨cl,done⟩).trans_eq eq) Q stable rfl
  have child {a : Σ v, G.holes v} (ha : a.1 ∈ R) : G.target a ∈ Q \ G.targets Q := by
    refine ⟨⟨a,ha.1,rfl⟩,?_⟩
    rintro ⟨b,h,e⟩
    exact ha.2 (G.uniq e ▸ h)
  have clear {i x} (hi : i ∈ R) (p : x ∈ G.Patch i) : x ∉ G.support Q := by
    rintro ⟨j,hj,q|⟨a,h⟩⟩
    · exact disjoint_left.mp (G.pairwise i j (fun e => hi.2 (e.symm ▸ hj))) p q
    rcases G.contact ⟨j,a⟩ i x h p with ⟨e,_⟩|⟨e,_⟩
    · exact hi.2 (e.symm ▸ hj)
    exact hi.2 ⟨⟨j,a⟩,cl hj,e.symm⟩
  have tip {a : Σ v, G.holes v} {x} (ha : a.1 ∈ R) (h : x ∈ range (G.strip a))
      (m : x ∈ G.support Q) : ∃ s, d (G.target a) (diskBoundary s) = x := by
    obtain ⟨j,hj,p|⟨b,k⟩⟩ := m
    · rcases G.contact a j _ h p with ⟨e,_⟩|⟨_,s,e⟩
      · exact (ha.2 (e ▸ hj)).elim
      exact ⟨s,((cap _ (child ha)).2.1 s).trans e⟩
    have ne : a ≠ ⟨j,b⟩ := fun e => ha.2 (by rw [e]; exact hj)
    exact (disjoint_left.mp (G.apart _ _ ne) h k).elim
  let B a := range (G.strip a) ∪ range (d (G.target a))
  have separate {a b : Σ v, G.holes v} (ha : a.1 ∈ R) (hb : b.1 ∈ R) (ne : a ≠ b) :
      Disjoint (B a) (B b) := by
    have cross {k l : Σ v, G.holes v} (hk : k.1 ∈ R) (hl : l.1 ∈ R) (n : k ≠ l) :
        Disjoint (range (G.strip k)) (range (d (G.target l))) := by
      apply disjoint_left.mpr
      intro x u v
      obtain ⟨s,e⟩ := tip hk u ((cap _ (child hl)).2.2 v)
      exact disjoint_left.mp (apart _ (child hk) _ (child hl) (G.uniq.ne n)) ⟨_,e⟩ v
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨G.apart _ _ ne,cross ha hb ne⟩,
       disjoint_union_right.mpr ⟨(cross hb ha ne.symm).symm,apart _ (child ha) _ (child hb) (G.uniq.ne ne)⟩⟩
  have rim {i} {a : Σ v, G.holes v} {x} (hi : i ∈ R) (ha : a.1 ∈ R) (p : x ∈ G.Patch i) (h : x ∈ B a) :
      i = a.1 ∧ ∃ s, G.strip a (s,0) = x := by
    rcases h with u|u
    · exact (G.contact a i x u p).resolve_right (fun e => hi.2 (e.1.symm ▸ (child ha).1))
    exact (clear hi p ((cap _ (child ha)).2.2 u)).elim
  let A i := G.Patch i ∪ ⋃ a, B ⟨i,a⟩
  have build (i) (hi : i ∈ R) : ∃ g, IsClosedEmbedding g ∧
      (∀ s, g (diskBoundary s) = G.f i (diskBoundary s)) ∧ range g = A i := by
    have plug (a : G.holes i) : ∃ g : StandardDisk → X, IsEmbedding g ∧
        (∀ s, g (diskBoundary s) = G.f i ((G.frame i).hole a (diskBoundary s))) ∧
        (∀ z : StandardDisk, ‖z.val‖ < 1 → g z ∉ G.Patch i) ∧ range g = B ⟨i,a⟩ := by
      let k := (⟨i,a⟩ : Σ v, G.holes v)
      obtain ⟨em,bd,sub⟩ := cap _ (child (a := k) hi)
      have last : range (fun s => G.strip k (s,1)) = range (d (G.target k) ∘ diskBoundary) :=
        (G.finish k).trans (congrArg range (funext fun s => (bd s).symm))
      have out (z : StandardDisk) (hz : ‖z.val‖ < 1) : d (G.target k) z ∉ range (G.strip k) := by
        intro h
        obtain ⟨s,e⟩ := tip hi h (sub (mem_range_self z))
        exact no_edge hz s (em.injective e)
      obtain ⟨g,eg,bg,im⟩ := splice_cap (G.emb k) em.isEmbedding last out
      refine ⟨g,eg.isEmbedding,fun s => (bg s).trans (G.start k s),?_,im⟩
      intro z hz p
      obtain ⟨s,e⟩ := (rim (a := k) hi hi p (im.subset (mem_range_self z))).2
      exact no_edge hz s (eg.injective ((bg s).trans e))
    choose g emb seam clean im using plug
    have sep (a b : G.holes i) (ne : a ≠ b) : Disjoint (range (g a)) (range (g b)) := by
      rw [im,im]
      exact separate hi hi (fun e => ne (eq_of_heq (Sigma.mk.inj e).2))
    obtain ⟨f,ef,keep,range_eq⟩ := (G.frame i).fill (G.cf i) (G.inj i) g emb seam clean sep
    exact ⟨f,ef,fun s => keep ((G.frame i).outside s),by simp only [range_eq,im,A,Patch]⟩
  choose! g em bd im using build
  refine ⟨g,fun i h => ⟨em i h,bd i h,?_⟩,?_⟩
  · rw [im i h]
    rintro x (p|p)
    · exact ⟨i,h.1,.inl p⟩
    obtain ⟨a,q|q⟩ := mem_iUnion.mp p
    · exact ⟨i,h.1,.inr ⟨a,q⟩⟩
    obtain ⟨j,hj,m⟩ := (cap _ (child (a := ⟨i,a⟩) h)).2.2 q
    exact ⟨j,cl hj,m⟩
  intro i hi j hj ne
  rw [im i hi,im j hj]
  apply disjoint_left.mpr
  rintro x (p|p) (q|q)
  · exact disjoint_left.mp (G.pairwise _ _ ne) p q
  · obtain ⟨a,h⟩ := mem_iUnion.mp q
    exact ne (rim hi hj p h).1
  · obtain ⟨a,h⟩ := mem_iUnion.mp p
    exact ne.symm (rim hj hi q h).1
  obtain ⟨a,u⟩ := mem_iUnion.mp p
  obtain ⟨b,v⟩ := mem_iUnion.mp q
  exact disjoint_left.mp (separate (a := ⟨i,a⟩) (b := ⟨j,b⟩) hi hj
    (fun e => ne (congrArg Sigma.fst e))) u v

end SurgeryData
end
end WeakSakuma
end
end

/-! ## PairResolution -/
section


/-!
# Transverse strips of a two-sheeted projection

An embedded disk in the two-sheeted cover has at most two preimages
over any projected point. Interchange the transverse axes to get the
second strip at a double curve.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Crossing
noncomputable section

def halfLevel : I := ⟨1/2,by constructor <;> norm_num⟩

theorem lo_zero : lo 0 = 0 := Subtype.ext (zero_div (2:ℝ))
theorem hi_zero : hi 0 = halfLevel :=
  Subtype.ext (congrArg (· / (2:ℝ)) (add_zero 1))

theorem north_in (s : T) : north (s,0) = (s,0,halfLevel) :=
  Prod.ext rfl (Prod.ext lo_zero hi_zero)

theorem north_out (s : T) : north (s,1) = (s,halfLevel,1) :=
  Prod.ext rfl (Prod.ext rfl hi_one)

theorem north_inside (t : I) (z : t ≠ 0) (o : t ≠ 1) :
    0 < lo t ∧ lo t < halfLevel ∧ halfLevel < hi t ∧ hi t < 1 := by
  have h : StrictMono hi := fun a b e =>
    div_lt_div_of_pos_right (add_lt_add_right (show a.val < b.val from e) 1) two_pos
  have p : 0 < t := lt_of_le_of_ne bot_le (Ne.symm z)
  have q : t < 1 := lt_of_le_of_ne le_top o
  exact ⟨lo_zero ▸ lo_strict p,lo_strict q,hi_zero ▸ h p,hi_one ▸ h q⟩

def AtMostTwo {D X : Type*} (f : D → X) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → f x = f y → f x = f z → y = z

theorem AtMostTwo.proj {X : Type} [TopologicalSpace X] {p : Tower.ConnectedCover X}
    (two : p.Two) {D : Type*} {d : D → p.E} (hd : Injective d) :
    AtMostTwo (p.q ∘ d) := by
  intro x y z a b e h
  obtain ⟨u,v,_,_,_,k⟩ := two (p.q (d x))
  rcases k (d x) rfl with i|i <;> rcases k (d y) e.symm with j|j <;>
    rcases k (d z) h.symm with l|l <;>
    first | exact (a (hd (i.trans j.symm))).elim
          | exact (b (hd (i.trans l.symm))).elim
          | exact hd (j.trans l.symm)

end
end WeakSakuma
end
end

/-! ## Laminar -/
section


/-!
# From disjoint annuli to a finite family of disk frames

For each source annulus take a Schoenflies disk on its inner boundary.
The data for different annuli only require that the annuli themselves
are disjoint. The outer disks with their collars attached can overlap.
We prove they are disjoint or strictly nested, recover the immediate
containing disk for each one, and cut all frames simultaneously.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

/-- Each annulus comes with a filling of its last boundary. The
union minus the first boundary is open and misses the source rim. -/
structure Annuli (L : Type) where
  band : L → T × I → StandardDisk
  emb : ∀ i, IsEmbedding (band i)
  separate : ∀ i j, i ≠ j → Disjoint (range (band i)) (range (band j))
  cap : L → StandardDisk → StandardDisk
  disk : ∀ i, IsEmbedding (cap i)
  seam : ∀ i, range (fun s => band i (s,1)) = range (cap i ∘ diskBoundary)
  clean : ∀ i z, ‖z.val‖ < 1 → cap i z ∉ range (band i)
  open_inside : ∀ i, IsOpen ((range (band i) ∪ range (cap i)) \ range (fun s => band i (s,0)))
  inner : ∀ i s, diskBoundary s ∉ range (band i) ∪ range (cap i)

namespace Annuli
variable {L : Type} (A : Annuli L)

def region (i : L) := range (A.band i) ∪ range (A.cap i)
def rim (i : L) := range (fun s => A.band i (s,0))
def core (i : L) := A.region i \ range (A.band i)
def span : Option L → Set StandardDisk
  | none => univ
  | some i => A.region i

theorem outer_exists (i : L) : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
    (∀ s, d (diskBoundary s) = A.band i (s,0)) ∧ range d = A.region i :=
  splice_cap (A.emb i) (A.disk i) (A.seam i) (A.clean i)

def outer (i : L) := (A.outer_exists i).choose

theorem outer_emb (i : L) : IsEmbedding (A.outer i) :=
  (A.outer_exists i).choose_spec.1.isEmbedding

theorem outer_bd (i : L) (s : T) : A.outer i (diskBoundary s) = A.band i (s,0) :=
  (A.outer_exists i).choose_spec.2.1 s

theorem outer_range (i : L) : range (A.outer i) = A.region i :=
  (A.outer_exists i).choose_spec.2.2

theorem band_sub (i : L) : range (A.band i) ⊆ A.region i := subset_union_left
theorem rim_sub (i : L) : A.rim i ⊆ range (A.band i) := by
  rintro _ ⟨s,rfl⟩
  exact mem_range_self _

theorem cap_sub (i : L) : A.core i ⊆ range (A.cap i) := by
  rintro _ ⟨h,e⟩
  exact h.resolve_left e

theorem avoids_edge (i : L) (s) : A.cap i (diskBoundary s) ∈ range (A.band i) := by
  have m : A.cap i (diskBoundary s) ∈ range (A.cap i ∘ diskBoundary) := mem_range_self _
  rw [← A.seam] at m
  obtain ⟨t,ht⟩ := m
  exact ⟨_,ht⟩

theorem before (i : L) (s : T) (r : I) (h : r < 1) :
    A.band i (s,r) ∉ range (A.cap i) := by
  rintro ⟨z,e⟩
  rcases disk_cases z with ⟨t,rfl⟩|hz
  · have m : A.band i (s,r) ∈ range (A.cap i ∘ diskBoundary) := ⟨_,e⟩
    rw [← A.seam] at m
    obtain ⟨u,hu⟩ := m
    exact h.ne (congrArg Prod.snd ((A.emb i).injective hu.symm))
  exact A.clean i z hz ⟨_,e.symm⟩

theorem region_closed (i : L) : IsClosed (A.region i) := by
  rw [← A.outer_range]
  exact (isCompact_range (A.outer_emb i).continuous).isClosed

theorem region_connected (i : L) : IsPreconnected (A.region i) := by
  letI := disk_contractible
  rw [← A.outer_range]
  exact isPreconnected_range (A.outer_emb i).continuous

theorem core_open (i : L) : IsOpen (A.core i) := by
  have e : A.core i = (A.region i \ A.rim i) \ range (A.band i) := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,fun m => h.2 (A.rim_sub i m)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [e]
  exact (A.open_inside i).sdiff (isCompact_range (A.emb i).continuous).isClosed

theorem stay_inside {i : L} {S : Set StandardDisk} (conn : IsPreconnected S)
    (d : Disjoint S (range (A.band i))) (m : (S ∩ A.region i).Nonempty) :
    S ⊆ A.core i := by
  obtain ⟨x,xs,xi⟩ := m
  refine conn.subset_left_of_subset_union (A.core_open i) (A.region_closed i).isOpen_compl
    (disjoint_left.mpr fun _ h k => k h.1) ?_ ⟨x,xs,xi,disjoint_left.mp d xs⟩
  intro y hy
  by_cases h : y ∈ A.region i
  · exact .inl ⟨h,disjoint_left.mp d hy⟩
  exact .inr h

/-- Mutual containment of the two boundary annuli would make the
union of the filled disks both open and closed in the source disk. -/
theorem no_cycle {i j : L} (a : range (A.band i) ⊆ A.core j)
    (b : range (A.band j) ⊆ A.core i) : False := by
  letI := disk_contractible
  have e : A.region i ∪ A.region j = A.core i ∪ A.core j := by
    ext x
    constructor
    · rintro (h|h)
      · by_cases k : x ∈ range (A.band i)
        · exact .inr (a k)
        exact .inl ⟨h,k⟩
      by_cases k : x ∈ range (A.band j)
      · exact .inl (b k)
      exact .inr ⟨h,k⟩
    exact fun h => h.imp (·.1) (·.1)
  have c : IsClopen (A.region i ∪ A.region j) :=
    ⟨(A.region_closed i).union (A.region_closed j),
      by rw [e]; exact (A.core_open i).union (A.core_open j)⟩
  rcases isClopen_iff.mp c with h|h
  · have k : A.band i (0,0) ∈ A.region i ∪ A.region j := .inl (A.band_sub i (mem_range_self _))
    rw [h] at k
    exact k
  have k : diskBoundary 0 ∈ A.region i ∪ A.region j := by rw [h]; exact mem_univ _
  exact k.elim (A.inner i 0) (A.inner j 0)

theorem laminar {i j : L} (ne : i ≠ j) (m : (A.region i ∩ A.region j).Nonempty) :
    A.region i ⊆ A.core j ∨ A.region j ⊆ A.core i := by
  by_cases a : Disjoint (A.region i) (range (A.band j))
  · exact .inl (A.stay_inside (A.region_connected i) a m)
  by_cases b : Disjoint (A.region j) (range (A.band i))
  · exact .inr (A.stay_inside (A.region_connected j) b (inter_comm _ _ ▸ m))
  obtain ⟨x,xi,xj⟩ := not_disjoint_iff.mp a
  obtain ⟨y,yj,yi⟩ := not_disjoint_iff.mp b
  exact (A.no_cycle
    (A.stay_inside (isPreconnected_range (A.emb i).continuous) (A.separate i j ne) ⟨y,yi,yj⟩)
    (A.stay_inside (isPreconnected_range (A.emb j).continuous) (A.separate j i ne.symm)
      ⟨x,xj,xi⟩)).elim

theorem core_strict (i : L) : A.core i ⊂ A.region i :=
  ⟨fun _ h => h.1,fun h => (h (A.band_sub i (mem_range_self (0,0)))).2 (mem_range_self _)⟩

theorem below {i j : L} (h : A.region i ⊂ A.region j) : A.region i ⊆ A.core j := by
  have ne : i ≠ j := by rintro rfl; exact h.2 (Subset.refl _)
  have m : A.band i (0,0) ∈ A.region i := A.band_sub i (mem_range_self _)
  rcases A.laminar ne ⟨_,m,h.1 m⟩ with k|k
  · exact k
  exact (h.2 (k.trans (A.core_strict i).1)).elim

theorem proper (i : L) : A.region i ⊂ A.span none :=
  ⟨subset_univ _,fun h => A.inner i 0 (h (mem_univ _))⟩

theorem order {v w : Option L} (ne : v ≠ w) (m : (A.span v ∩ A.span w).Nonempty) :
    A.span v ⊂ A.span w ∨ A.span w ⊂ A.span v := by
  cases v <;> cases w
  · exact (ne rfl).elim
  · exact .inr (A.proper _)
  · exact .inl (A.proper _)
  · rcases A.laminar (fun h => ne (congrArg some h)) m with h|h
    · exact .inl (lt_of_le_of_lt h (A.core_strict _))
    exact .inr (lt_of_le_of_lt h (A.core_strict _))

variable [Fintype L]

theorem exists_parent (i : L) : ∃ v, A.region i ⊂ A.span v ∧
    ∀ w, A.region i ⊂ A.span w → A.span v ⊆ A.span w := by
  let S := {v | A.region i ⊂ A.span v}
  obtain ⟨v,hv,p⟩ := Set.Finite.exists_minimalFor A.span S S.toFinite ⟨none,A.proper i⟩
  change A.region i ⊂ A.span v at hv
  refine ⟨v,hv,?_⟩
  intro w hw
  by_cases e : v = w
  · subst w; exact Subset.refl _
  have m : A.band i (0,0) ∈ A.region i := A.band_sub i (mem_range_self _)
  exact (A.order e ⟨_,hv.1 m,hw.1 m⟩).elim (·.1) (fun h => p hw h.1)

def parent (i : L) := (A.exists_parent i).choose
abbrev Holes (v : Option L) := {i : L // A.parent i = v}

theorem parent_lt (i : L) : A.region i ⊂ A.span (A.parent i) :=
  (A.exists_parent i).choose_spec.1

theorem closest {i : L} {v : Option L} (h : A.region i ⊂ A.span v) :
    A.span (A.parent i) ⊆ A.span v :=
  (A.exists_parent i).choose_spec.2 _ h

theorem child_lt {v : Option L} (i : A.Holes v) :
    A.region i.val ⊂ A.span v := by simpa only [i.property] using A.parent_lt i.val

theorem siblings {v : Option L} (i j : A.Holes v) (ne : i ≠ j) :
    Disjoint (A.region i.val) (A.region j.val) := by
  apply disjoint_left.mpr
  intro x a b
  rcases A.order (v := some i.val) (w := some j.val)
    (fun e => ne (Subtype.ext (Option.some.inj e))) ⟨x,a,b⟩ with h|h
  · have k := A.closest (i := i.val) h
    rw [i.property] at k
    exact (A.child_lt j).2 k
  have k := A.closest (i := j.val) h
  rw [j.property] at k
  exact (A.child_lt i).2 k

/-- Each strict descendant lies inside a direct child. -/
theorem through_child {i : L} {v : Option L} (h : A.region i ⊂ A.span v) :
    ∃ j : A.Holes v, A.region i ⊆ A.region j.val := by
  let S := {j | A.region i ⊆ A.region j ∧ A.region j ⊂ A.span v}
  obtain ⟨j,⟨a,b⟩,p⟩ := Set.Finite.exists_maximalFor A.region S S.toFinite
    ⟨i,Subset.refl _,h⟩
  have e : A.parent j = v := by
    by_contra ne
    have k := A.closest b
    have d := A.parent_lt j
    have m : A.band j (0,0) ∈ A.region j := A.band_sub j (mem_range_self _)
    rcases A.order ne ⟨_,d.1 m,b.1 m⟩ with l|l
    · cases u : A.parent j with
      | none => rw [u] at l; exact l.2 (subset_univ _)
      | some t =>
        rw [u] at l d
        exact d.2 (p (j := t) ⟨a.trans d.1,l⟩ d.1)
    exact l.2 k
  exact ⟨⟨j,e⟩,a⟩

def piece : Option L → StandardDisk → StandardDisk
  | none => id
  | some i => A.cap i

omit [Fintype L] in
theorem piece_emb (v : Option L) : IsEmbedding (A.piece v) := by
  cases v
  · exact IsEmbedding.id
  exact A.disk _

omit [Fintype L] in
theorem piece_sub (v : Option L) : range (A.piece v) ⊆ A.span v := by
  cases v
  · exact subset_univ _
  exact subset_union_right

omit [Fintype L] in
theorem sits {i : L} {v : Option L} (h : A.region i ⊂ A.span v) :
    A.region i ⊆ range (A.piece v) := by
  cases v
  · exact fun x _ => ⟨x,rfl⟩
  exact (A.below h).trans (A.cap_sub _)

omit [Fintype L] in
theorem avoids_boundary {i : L} {v : Option L} (h : A.region i ⊂ A.span v) (s : T) :
    A.piece v (diskBoundary s) ∉ A.region i := by
  cases v with
  | none => exact A.inner i s
  | some j => exact fun m => (A.below h m).2 (A.avoids_edge j s)

def hole {v : Option L} (i : A.Holes v) := invFun (A.piece v) ∘ A.outer i.val

theorem coord {v : Option L} (i : A.Holes v) : A.piece v ∘ A.hole i = A.outer i.val := by
  funext z
  have r : A.outer i.val z ∈ A.region i.val := by rw [← A.outer_range]; exact mem_range_self _
  obtain ⟨w,e⟩ := A.sits (A.child_lt i) r
  change A.piece v (invFun (A.piece v) (A.outer i.val z)) = _
  rw [← e,leftInverse_invFun (A.piece_emb v).injective]

theorem coord_mem {v : Option L} (i : A.Holes v) (z : StandardDisk) :
    A.piece v (A.hole i z) ∈ A.region i.val := by
  rw [← A.outer_range,show A.piece v (A.hole i z) = _ from congrFun (A.coord i) z]
  exact mem_range_self _

def body (v : Option L) :=
  {z | ∀ i : A.Holes v, A.piece v z ∉ A.region i.val \ A.rim i.val}

theorem body_closed (v : Option L) : IsClosed (A.body v) := by
  have e : A.body v = ⋂ i : A.Holes v,
      A.piece v ⁻¹' (A.region i.val \ A.rim i.val)ᶜ := by
    ext z
    rw [mem_iInter]; rfl
  rw [e]
  exact isClosed_iInter fun i =>
    (A.open_inside i.val).isClosed_compl.preimage (A.piece_emb v).continuous

theorem body_edge {v : Option L} (i : A.Holes v) (z : StandardDisk) :
    A.hole i z ∈ A.body v ↔ ∃ s, diskBoundary s = z := by
  constructor
  · intro h
    have m : A.piece v (A.hole i z) ∈ A.rim i.val := by
      by_contra e
      exact h i ⟨A.coord_mem i z,e⟩
    obtain ⟨s,e⟩ := m
    exact ⟨s,(A.outer_emb i.val).injective
      ((A.outer_bd _ _).trans (e.trans (congrFun (A.coord i) z)))⟩
  rintro ⟨s,rfl⟩ j ⟨h,k⟩
  by_cases e : i = j
  · subst j
    exact k ⟨s,((congrFun (A.coord i) _).trans (A.outer_bd _ _)).symm⟩
  exact disjoint_left.mp (A.siblings i j e) (A.coord_mem i _) h

def frame (v : Option L) : DiskFrame (A.Holes v) where
  body := A.body v
  closed := A.body_closed v
  hole := A.hole
  emb i := by
    apply (A.piece_emb v).of_comp_iff.mp
    rw [A.coord]
    exact A.outer_emb i.val
  sep i j e := by
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,h⟩
    exact disjoint_left.mp (A.siblings i j e) (A.coord_mem i z) (h ▸ A.coord_mem j w)
  cover z := by
    by_cases h : z ∈ A.body v
    · exact .inl h
    change ¬ ∀ i : A.Holes v, A.piece v z ∉ A.region i.val \ A.rim i.val at h
    push Not at h
    obtain ⟨i,m,_⟩ := h
    rw [← A.outer_range] at m
    obtain ⟨w,e⟩ := m
    exact .inr ⟨i,w,(A.piece_emb v).injective ((congrFun (A.coord i) w).trans e)⟩
  edge := A.body_edge
  outside s := fun i m => A.avoids_boundary (A.child_lt i) s m.1

theorem only_rim {v : Option L} {i : L} {x : StandardDisk} (h : A.region i ⊂ A.span v)
    (m : x ∈ A.piece v '' A.body v) (p : x ∈ A.region i) : x ∈ A.rim i := by
  obtain ⟨j,sub⟩ := A.through_child h
  obtain ⟨z,hz,rfl⟩ := m
  have r : A.piece v z ∈ A.rim j.val := by
    by_contra e
    exact hz j ⟨sub p,e⟩
  by_cases eq : i = j.val
  · rw [eq]; exact r
  rcases A.laminar eq ⟨_,p,sub p⟩ with g|g
  · exact ((g p).2 (A.rim_sub _ r)).elim
  exact ((A.core_strict i).2 (sub.trans g)).elim

theorem no_overlap {v w : Option L} {x : StandardDisk} (h : A.span v ⊂ A.span w)
    (m : x ∈ A.piece v '' A.body v) (p : x ∈ A.piece w '' A.body w) : False := by
  cases v with
  | none => exact h.2 (subset_univ _)
  | some i =>
    obtain ⟨z,_,rfl⟩ := m
    obtain ⟨s,e⟩ := A.only_rim (i := i) h p (.inr (mem_range_self _))
    exact A.before i s 0 zero_lt_one ⟨z,e.symm⟩

theorem piece_apart (v w : Option L) (ne : v ≠ w) :
    Disjoint (A.piece v '' A.body v) (A.piece w '' A.body w) := by
  apply disjoint_left.mpr
  intro x m p
  rcases A.order ne ⟨x,A.piece_sub v (image_subset_range _ _ m),
    A.piece_sub w (image_subset_range _ _ p)⟩ with h|h
  · exact A.no_overlap h m p
  exact A.no_overlap h p m

theorem cut (i : L) (s : T) (t : I) (l : 0 < t) (r : t < 1) (v : Option L) :
    A.band i (s,t) ∉ A.piece v '' A.body v := by
  intro h
  have hv := A.piece_sub v (image_subset_range _ _ h)
  have hi : A.band i (s,t) ∈ A.region i := A.band_sub _ (mem_range_self _)
  by_cases e : v = some i
  · subst v
    exact A.before i s t r (image_subset_range _ _ h)
  rcases A.order e ⟨_,hv,hi⟩ with k|k
  · cases v with
    | none => exact k.2 (subset_univ _)
    | some j => exact (A.below (i := j) k hv).2 (mem_range_self _)
  obtain ⟨a,eq⟩ := A.only_rim k h hi
  exact l.ne (congrArg Prod.snd ((A.emb i).injective eq))

/-- Canonical reindexing by the immediate containing piece. -/
def labels : (Σ v, A.Holes v) ≃ L := Equiv.sigmaFiberEquiv A.parent

end Annuli
end
end WeakSakuma
end
end

/-! ## StarGraph -/
section


/-!
# Truncating vertex stars inside a prescribed triangulated space

Each disk patch is assigned a vertex whose coordinate is strictly larger
than a fixed positive threshold everywhere on the corresponding image.
The graph is retained inside a union of products of source patches with
closed truncated stars. No convexity of the target stars is assumed.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Tower Metric Function
noncomputable section

variable {V : Type} [Fintype V]

structure StarGraph (K : Tower.Complex V) (f : StandardDisk → ↥K.points) (a : ℝ) (n : ℕ) where
  S : Fin n → Set ℂ
  v : Fin n → V
  pos : 0 < a
  small : ∀ i, S i ⊆ closedBall 0 1
  cover : ∀ z : StandardDisk, ∃ i, z.val ∈ S i
  inside : ∀ z : StandardDisk, ∀ i, z.val ∈ S i → a < (f z).val (v i)
  compactS : ∀ i, IsCompact (S i)
  convexS : ∀ i, Convex ℝ (S i)
  nonempty : ∀ i, (S i).Nonempty

namespace StarGraph

variable {K : Tower.Complex V} {f : StandardDisk → ↥K.points} {a : ℝ} {n : ℕ}
    (L : StarGraph K f a n)

def patch (i : Fin n) : Set ↥K.points := {y | a ≤ y.val (L.v i)}

def block : Set (ℂ × ↥K.points) := ⋃ i, L.S i ×ˢ L.patch i

theorem compactPatch (i) : IsCompact (L.patch i) := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  exact (isClosed_le continuous_const ((continuous_apply (L.v i)).comp continuous_subtype_val)).isCompact

theorem compact : IsCompact L.block :=
  isCompact_iUnion fun i => (L.compactS i).prod (L.compactPatch i)

def graph (z : StandardDisk) : L.block :=
  ⟨(z.val,f z),by
    obtain ⟨i,hi⟩ := L.cover z
    exact mem_iUnion.mpr ⟨i,hi,(L.inside z i hi).le⟩⟩

def base (x : L.block) : StandardDisk :=
  ⟨x.val.1,by
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact L.small i hi.1⟩

theorem graph_cont (cf : Continuous f) : Continuous L.graph :=
  (continuous_subtype_val.prodMk cf).subtype_mk _

theorem base_cont : Continuous L.base := continuous_subtype_val.fst.subtype_mk _

def stage : Stage ↥L.block where
  X := ↥K.points
  f := fun x => x.val.2
  cf := continuous_subtype_val.snd

/-- Sum of the common coordinate weights of two points. -/
def shared (x y : ↥K.points) : ℝ := ∑ u, min (x.val u) (y.val u)

theorem shared_le (x y : ↥K.points) : shared x y ≤ 1 :=
  (Finset.sum_le_sum (s := Finset.univ) fun i _ => min_le_left (x.val i) (y.val i)).trans_eq
    (K.total _ x.property)

theorem common_le (x y : ↥K.points) (u : V) :
    min (x.val u) (y.val u) ≤ shared x y :=
  Finset.single_le_sum (f := fun w => min (x.val w) (y.val w))
    (fun w _ => le_min (K.nonneg _ x.property w) (K.nonneg _ y.property w)) (Finset.mem_univ u)

theorem shared_pos {x y : ↥K.points} {i} (hx : x ∈ L.patch i) (hy : y ∈ L.patch i) :
    0 < shared x y :=
  lt_of_lt_of_le L.pos ((le_min hx hy).trans (common_le x y (L.v i)))

def common (x y : ↥K.points) (u : V) := min (x.val u) (y.val u) / shared x y

theorem common_left (x y : ↥K.points) (u : V) (h : x.val u = 0) :
    common x y u = 0 := by
  rw [common,h,min_eq_left (K.nonneg _ y.property u),zero_div]

theorem common_right (x y : ↥K.points) (u : V) (h : y.val u = 0) :
    common x y u = 0 := by
  rw [common,h,min_eq_right (K.nonneg _ x.property u),zero_div]

def meet (x y : ↥K.points) (pos : 0 < shared x y) : K.points :=
  ⟨common x y,by
    refine K.face _ x.property _ (fun u => ?_) ?_ (common_left x y)
    · exact div_nonneg (le_min (K.nonneg _ x.property u) (K.nonneg _ y.property u)) pos.le
    simp only [common,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ pos.ne'⟩

theorem meet_min {x y : ↥K.points} (pos : 0 < shared x y) (i : V) :
    min (x.val i) (y.val i) ≤ (meet x y pos).val i :=
  (le_div_iff₀ pos).mpr (mul_le_of_le_one_right
    (le_min (K.nonneg _ x.property _) (K.nonneg _ y.property _)) (shared_le _ _))

/-- Both supports lie in one simplex. This includes a point and any
point of a face, as well as a vertex and a point in its closed star. -/
def SameFace (x y : ↥K.points) : Prop :=
  ∃ z : ↥K.points, ∀ u, z.val u = 0 → x.val u = 0 ∧ y.val u = 0

theorem same_of_sub {x y : ↥K.points} (sub : ∀ u, x.val u = 0 → y.val u = 0) :
    SameFace x y := ⟨x,fun i h => ⟨h,sub i h⟩⟩

def line (x y : ↥K.points) (sub : SameFace x y) (t : I) : K.points :=
  ⟨fun u => (1-t.val) * x.val u + t.val * y.val u,by
    obtain ⟨z,h⟩ := sub
    refine K.mix z.property x.property y.property (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel 1 t.val) ?_
    intro i hi
    simp [(h i hi).1,(h i hi).2]⟩

theorem line_min {x y : ↥K.points} (sub : SameFace x y) (t : I) (i : V) :
    min (x.val i) (y.val i) ≤ (line x y sub t).val i := by
  have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (x.val i) (y.val i))
    (sub_nonneg.mpr t.property.2)) (mul_le_mul_of_nonneg_left (min_le_right (x.val i) (y.val i))
      t.property.1)
  rw [← add_mul,sub_add_cancel,one_mul] at h
  exact h

@[simp] theorem line_zero (x y : ↥K.points) (sub : SameFace x y) :
    line x y sub 0 = x := by ext u; simp [line]

@[simp] theorem line_one (x y : ↥K.points) (sub : SameFace x y) :
    line x y sub 1 = y := by ext u; simp [line]

theorem continuous_line {X : Type*} [TopologicalSpace X]
    {x y : X → ↥K.points} {t : X → I} (cx : Continuous x) (cy : Continuous y) (ct : Continuous t)
    (sub : ∀ p, SameFace (x p) (y p)) :
    Continuous (fun p => line (x p) (y p) (sub p) (t p)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  exact ((continuous_const.sub ct.subtype_val).mul ((continuous_apply i).comp cx.subtype_val)).add
    (ct.subtype_val.mul ((continuous_apply i).comp cy.subtype_val))

/-- Lower bounds on barycentric coordinates are preserved along the two
segments through the normalized common part. This treats both open and
truncated stars. -/
theorem region_preconnected {U : Set ↥K.points} (i : V) (pos : ∀ x ∈ U, 0 < x.val i)
    (keep : ∀ x ∈ U, ∀ y ∈ U, ∀ z : ↥K.points,
      (∀ j, min (x.val j) (y.val j) ≤ z.val j) → z ∈ U) :
    IsPreconnected U := by
  rcases U.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h]; exact isPreconnected_empty
  have path {x y} (hx : x ∈ U) (hy : y ∈ U) (sub : ∀ j, x.val j = 0 → y.val j = 0) :
      JoinedIn U x y :=
    let sub := same_of_sub sub
    ⟨⟨⟨line x y sub,continuous_line (continuous_const (y := x)) (continuous_const (y := y))
      continuous_id (fun _ => sub)⟩,line_zero x y sub,line_one x y sub⟩,
      fun t => keep x hx y hy _ (line_min sub t)⟩
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  refine ⟨x,hx,?_⟩
  intro y hy
  have p := (lt_min (pos x hx) (pos y hy)).trans_le (common_le x y i)
  have m := keep x hx y hy _ (meet_min p)
  exact (path hx m (common_left x y)).trans (path hy m (common_right x y)).symm

theorem inter_preconnected (i j : Fin n) : IsPreconnected (L.patch i ∩ L.patch j) :=
  region_preconnected (L.v i) (fun _ h => L.pos.trans_le h.1) fun _ x _ y _ m =>
    ⟨(le_min x.1 y.1).trans (m _),(le_min x.2 y.2).trans (m _)⟩

theorem shared_cont {X : Type*} [TopologicalSpace X] {x y : X → ↥K.points}
    (cx : Continuous x) (cy : Continuous y) : Continuous (fun p => shared (x p) (y p)) :=
  continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp cx.subtype_val).min ((continuous_apply i).comp cy.subtype_val))

theorem meet_cont {X : Type*} [TopologicalSpace X] {x y : X → ↥K.points}
    (cx : Continuous x) (cy : Continuous y) (pos : ∀ p, 0 < shared (x p) (y p)) :
    Continuous (fun p => meet (x p) (y p) (pos p)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  exact (((continuous_apply i).comp cx.subtype_val).min
    ((continuous_apply i).comp cy.subtype_val)).div₀ (shared_cont cx cy) (fun p => (pos p).ne')

theorem common_positive (x : L.block) : 0 < shared x.val.2 (f (L.base x)) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
  exact L.shared_pos hi.2 (L.inside (L.base x) i hi.1).le

def mid (x : L.block) : K.points := meet x.val.2 (f (L.base x)) (L.common_positive x)

theorem mid_cont (cf : Continuous f) : Continuous L.mid :=
  meet_cont continuous_subtype_val.snd (cf.comp L.base_cont) L.common_positive

theorem mid_mem (x : L.block) {i} (hi : x.val ∈ L.S i ×ˢ L.patch i) : L.mid x ∈ L.patch i :=
  (le_min hi.2 (L.inside (L.base x) i hi.1).le).trans (meet_min (L.common_positive x) _)

def middle (x : L.block) : L.block :=
  ⟨(x.val.1, L.mid x),by
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact mem_iUnion.mpr ⟨i,hi.1,L.mid_mem x hi⟩⟩

theorem middle_cont (cf : Continuous f) : Continuous L.middle :=
  (continuous_subtype_val.fst.prodMk (L.mid_cont cf)).subtype_mk _

/-- Either endpoint can be moved to the common face, remaining in
every truncated star that contains both endpoints. -/
def toward (cf : Continuous f) (u : C(↥L.block,↥L.block))
    (src : ∀ x, u x = x ∨ u x = L.graph (L.base x)) :
    ContinuousMap.Homotopy u (⟨L.middle,L.middle_cont cf⟩ : C(↥L.block,↥L.block)) := by
  have sub (x : L.block) (i) : (u x).val.2.val i = 0 → (L.mid x).val i = 0 := by
    rcases src x with h|h
    · rw [h]
      exact common_left _ _ _
    rw [h]
    exact common_right _ _ _
  have sub (x) := same_of_sub (sub x)
  let H (p : I × ↥L.block) := (p.2.val.1,line (u p.2).val.2 (L.mid p.2) (sub p.2) p.1)
  have cH : Continuous H :=
    continuous_snd.subtype_val.fst.prodMk
      (continuous_line (u.continuous.comp continuous_snd).subtype_val.snd
        ((L.mid_cont cf).comp continuous_snd) continuous_fst (fun p => sub p.2))
  have mem (p : I × ↥L.block) : H p ∈ L.block := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp p.2.property
    have m : (u p.2).val.2 ∈ L.patch i := by
      rcases src p.2 with h|h
      · rw [h]
        exact hi.2
      rw [h]
      exact (L.inside (L.base p.2) i hi.1).le
    exact mem_iUnion.mpr ⟨i,hi.1,(le_min m (L.mid_mem p.2 hi)).trans (line_min (sub p.2) p.1 _)⟩
  refine ⟨⟨fun p => ⟨H p,mem p⟩,cH.subtype_mk _⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    change H (0,x) = (u x).val
    simp only [H,line_zero]
    apply Prod.ext
    · rcases src x with h|h <;> rw [h]
      rfl
    rfl
  intro x
  apply Subtype.ext
  change H (1,x) = (x.val.1,L.mid x)
  simp only [H,line_one]

theorem contractible (cf : Continuous f) : ContractibleSpace L.block := by
  letI : ContractibleSpace StandardDisk := disk_contractible
  let b : C(↥L.block,StandardDisk) := ⟨L.base,L.base_cont⟩
  let g : C(StandardDisk,↥L.block) := ⟨L.graph,L.graph_cont cf⟩
  let r := L.toward cf (ContinuousMap.id _) (fun _ => .inl rfl)
  let s := L.toward cf (g.comp b) (fun _ => .inr rfl)
  obtain ⟨p,hp⟩ := ((id_nullhomotopic StandardDisk).comp_right g).comp_left b
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨p,⟨(r.trans s.symm).trans hp.some⟩⟩

theorem exists_of_strict (cf : Continuous f) (ha : 0 < a)
    (h : ∀ y : ↥K.points, ∃ v, a < y.val v) : ∃ n, Nonempty (StarGraph K f a n) := by
  let U (v : V) := {z : StandardDisk | a < (f z).val v}
  have op (v) : IsOpen (U v) :=
    isOpen_lt continuous_const ((continuous_apply v).comp cf.subtype_val)
  have cov : univ ⊆ ⋃ v, U v :=
    fun z _ => mem_iUnion.mpr (h (f z))
  obtain ⟨δ,hδ,hc⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cov
  choose k hk using fun x => hc x (mem_univ x)
  obtain ⟨t,_,ht,balls⟩ := finite_cover_balls_of_compact
    (show IsCompact (univ : Set StandardDisk) from isCompact_univ) (half_pos hδ)
  letI := ht.fintype
  let c (i : Fin (Fintype.card t)) : StandardDisk := ((Fintype.equivFin t).symm i).val
  let S (i) := closedBall (0 : ℂ) 1 ∩ closedBall (c i).val (δ/2)
  have cover (z : StandardDisk) : ∃ i, z.val ∈ S i := by
    obtain ⟨w,hw⟩ := mem_iUnion.mp (balls (mem_univ z))
    obtain ⟨m,hm⟩ := mem_iUnion.mp hw
    refine ⟨Fintype.equivFin t ⟨w,m⟩,z.property,?_⟩
    have same : c (Fintype.equivFin t ⟨w,m⟩) = w := by simp [c]
    rw [same]
    exact (Metric.mem_ball.mp hm).le
  have good (z : StandardDisk) (i) (hi : z.val ∈ S i) : z ∈ U (k (c i)) :=
    hk (c i) (lt_of_le_of_lt (show dist z (c i) ≤ δ/2 from hi.2) (half_lt_self hδ))
  refine ⟨Fintype.card t,⟨⟨S,k ∘ c,ha,fun _ => inter_subset_left, cover, good,?_,?_,?_⟩⟩⟩
  · intro i
    exact (isCompact_closedBall _ _).inter_right isClosed_closedBall
  · intro i
    exact (convex_closedBall _ _).inter (convex_closedBall _ _)
  intro i
  exact ⟨_,(c i).property,mem_closedBall_self (half_pos hδ).le⟩

/-- A finite complex with at most four vertices through each simplex
has a coordinate strictly above any threshold below one quarter. -/
theorem large_coordinate (ha : 0 < a) (hsmall : a < 1/4)
    (hdim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    (x : ↥K.points) : ∃ v, a < x.val v := by
  classical
  let S := Finset.univ.filter fun v => x.val v ≠ 0
  have eq : (↑S : Set V) = {v | x.val v ≠ 0} := by ext; simp [S]
  have count : S.card ≤ 4 := by
    rw [← Set.ncard_coe_finset,eq]
    exact hdim _ x.property
  have mass : ∑ i ∈ S, x.val i = 1 := by
    refine Eq.trans ?_ (K.total _ x.property)
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa [S] using hi)
  by_contra! small
  have c : (S.card : ℝ) ≤ 4 := by exact_mod_cast count
  have low : ∑ i ∈ S, x.val i ≤ ∑ _ ∈ S, a := Finset.sum_le_sum (fun i _ => small i)
  rw [mass,Finset.sum_const,nsmul_eq_mul] at low
  linarith [mul_le_mul_of_nonneg_right c ha.le]

theorem exists_of_three (cf : Continuous f) (ha : 0 < a) (hsmall : a < 1/4)
    (hdim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    ∃ n, Nonempty (StarGraph K f a n) :=
  exists_of_strict cf ha (large_coordinate ha hsmall hdim)

end StarGraph
end
end WeakSakuma
end
end

/-! ## StarTower -/
section


/-!
# Towers on graphs over truncated closed stars

The lift of each incident set is determined by its surviving patch
coincidences. These local charts are available throughout the tower.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)

/-- The part of the thick graph assigned to a given source patch. -/
def cell (i : Fin n) : Set ↥L.block := Subtype.val ⁻¹' (L.S i ×ˢ L.patch i)

theorem cell_cover (x : L.block) : ∃ i, x ∈ L.cell i :=
  by obtain ⟨i,hi⟩ := mem_iUnion.mp x.property; exact ⟨i,hi⟩

theorem cell_compact (i) : IsCompact (L.cell i) := by
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  exact (((L.compactS i).prod (L.compactPatch i)).isClosed.preimage continuous_subtype_val).isCompact

theorem cell_target (i) : L.stage.f '' L.cell i = L.patch i := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  obtain ⟨w,hw⟩ := L.nonempty i
  intro hy
  exact ⟨⟨(w,y),mem_iUnion.mpr ⟨i,hw,hy⟩⟩,⟨hw,hy⟩,rfl⟩

theorem cell_coincidences (hc : ∀ i j, IsPreconnected (L.patch i ∩ L.patch j))
    (k : Fin n × Fin n) :
    IsPreconnected (coincidences (imageStage L.stage) L.cell k) := by
  obtain ⟨i,j⟩ := k
  let W := (L.S i ×ˢ L.S j) ×ˢ (L.patch i ∩ L.patch j)
  letI : PreconnectedSpace ↥W := isPreconnected_iff_preconnectedSpace.mp
    (((L.convexS i).isPreconnected.prod (L.convexS j).isPreconnected).prod (hc i j))
  let b (p : W) : ↥L.block × ↥L.block :=
    (⟨(p.val.1.1,p.val.2),mem_iUnion.mpr ⟨i,p.property.1.1,p.property.2.1⟩⟩,
     ⟨(p.val.1.2,p.val.2),mem_iUnion.mpr ⟨j,p.property.1.2,p.property.2.2⟩⟩)
  have cb : Continuous b :=
    ((continuous_subtype_val.fst.fst.prodMk continuous_subtype_val.snd).subtype_mk _).prodMk
      ((continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.snd).subtype_mk _)
  have eq : coincidences (imageStage L.stage) L.cell (i,j) = range b := by
    ext p
    obtain ⟨⟨⟨x,y⟩,hxy⟩,⟨⟨z,v⟩,hzv⟩⟩ := p
    constructor
    · rintro ⟨hx,hz,eq⟩
      have same : y = v := congrArg Subtype.val eq
      subst v
      exact ⟨⟨((x,z),y),⟨hx.1,hz.1⟩,hx.2,hz.2⟩,rfl⟩
    · rintro ⟨q,hq⟩
      rw [← hq]
      exact ⟨⟨q.property.1.1,q.property.2.1⟩,⟨q.property.1.2,q.property.2.2⟩,rfl⟩
  rw [eq]
  exact isPreconnected_range cb

variable {B : Stage ↥L.block}

def piece (B : Stage ↥L.block) (i : Fin n) : Set B.X := B.f '' L.cell i

theorem piece_compact (B : Stage ↥L.block) (i) : IsCompact (L.piece B i) :=
  (L.cell_compact i).image B.cf

theorem piece_target (r : Projection L.stage B) (i) :
    r.q '' L.piece B i = L.patch i := by
  unfold piece
  rw [image_image]
  exact (congrArg (fun g => g '' L.cell i) (funext r.proj)).trans (L.cell_target i)

theorem piece_cover (full : Full B) (x : B.X) : ∃ i, x ∈ L.piece B i := by
  obtain ⟨p,rfl⟩ := full x
  obtain ⟨i,h⟩ := L.cell_cover p
  exact ⟨i,p,h,rfl⟩

def incident (B : Stage ↥L.block) (x : B.X) : Set B.X :=
  ⋃ i : {i // x ∈ L.piece B i}, L.piece B i.val

def localTarget (B : Stage ↥L.block) (x : B.X) : Set ↥K.points :=
  ⋃ i : {i // x ∈ L.piece B i}, L.patch i.val

theorem incident_compact (B : Stage ↥L.block) (x : B.X) : IsCompact (L.incident B x) :=
  isCompact_iUnion fun i => L.piece_compact B i.val

theorem incident_target (r : Projection L.stage B) (x : B.X) :
    r.q '' L.incident B x = L.localTarget B x := by
  unfold incident localTarget
  rw [image_iUnion]
  exact congrArg (fun u => ⋃ i : {i // x ∈ L.piece B i}, u (i.val)) (funext (L.piece_target r))

theorem incident_neighborhood (full : Full B) (x : B.X) : x ∈ interior (L.incident B x) := by
  let C := ⋃ i : {i // x ∉ L.piece B i}, L.piece B i.val
  have cl : IsClosed C := isClosed_iUnion_of_finite fun i => (L.piece_compact B i.val).isClosed
  have sub : Cᶜ ⊆ L.incident B x := by
    intro y hy
    obtain ⟨i,hi⟩ := L.piece_cover full y
    by_cases h : x ∈ L.piece B i
    · exact mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩
    exact False.elim (hy (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩))
  apply interior_maximal sub cl.isOpen_compl
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact i.property hi

/-- Two lifted copies agree over their entire original intersection
as soon as they meet somewhere. -/
theorem coincide_of_meet (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) {i j : Fin n} (meet : (L.piece B i ∩ L.piece B j).Nonempty)
    {p q : B.X} (hp : p ∈ L.piece B i) (hq : q ∈ L.piece B j)
    (eq : r.q p = r.q q) : p = q := by
  obtain ⟨z,⟨x,hx,xz⟩,⟨y,hy,yz⟩⟩ := meet
  have h := xz.trans yz.symm
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  rw [r.proj,r.proj] at eq
  exact tr.whole (i,j) ⟨(x,y),⟨hx,hy,Subtype.ext (r.down h)⟩,h⟩
    (a,b) ⟨ha,hb,Subtype.ext eq⟩

theorem inj_incident (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) : InjOn r.q (L.incident B x) := by
  intro p hp q hq eq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  exact L.coincide_of_meet tr r (i := i.val) (j := j.val)
    ⟨x,i.property,j.property⟩ hi hj eq

theorem chart (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) :
    ∃ e : ↥(L.incident B x) ≃ₜ ↥(L.localTarget B x), ∀ y, (e y).val = r.q y.val := by
  letI : CompactSpace ↥(L.incident B x) := isCompact_iff_compactSpace.mp (L.incident_compact B x)
  have maps : MapsTo r.q (L.incident B x) (L.localTarget B x) := by
    intro y hy
    rw [← L.incident_target r x]
    exact ⟨y,hy,rfl⟩
  let q := maps.restrict _ _ _
  have bij : Bijective q := by
    constructor
    · exact fun p q e => Subtype.ext
        (L.inj_incident tr r x p.property q.property (congrArg Subtype.val e))
    intro y
    obtain ⟨y,mem⟩ := y
    rw [← L.incident_target r x] at mem
    obtain ⟨p,hp,eq⟩ := mem
    exact ⟨⟨p,hp⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective q bij
  have ce : Continuous e := r.cont.restrict maps
  exact ⟨ce.homeoOfEquivCompactToT2,fun _ => rfl⟩

theorem target_open_at_graph (B : Stage ↥L.block) (z : StandardDisk) :
    f z ∈ interior (L.localTarget B (B.f (L.graph z))) := by
  obtain ⟨i,hi⟩ := L.cover z
  let U : Set ↥K.points := {y | a < y.val (L.v i)}
  have op : IsOpen U := isOpen_lt continuous_const
    ((continuous_apply (L.v i)).comp continuous_subtype_val)
  have mem : B.f (L.graph z) ∈ L.piece B i :=
    ⟨L.graph z,⟨hi,(L.inside z i hi).le⟩,rfl⟩
  have sub : U ⊆ L.localTarget B (B.f (L.graph z)) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨i,mem⟩,(show a < y.val (L.v i) from hy).le⟩
  exact interior_maximal sub op (L.inside z i hi)

theorem chart_strict (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) (hx : r.q x ∈ interior (L.localTarget B x)) :
    ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e := by
  obtain ⟨e,proj⟩ := L.chart tr r x
  let s : ↥(L.localTarget B x) → B.X := fun y => (e.symm y).val
  have cs : Continuous s := e.symm.continuous.subtype_val
  have sec (y) : r.q (s y) = y.val :=
    (proj (e.symm y)).symm.trans (congrArg Subtype.val (e.apply_symm_apply y))
  have li : IsLocallyInjective r.q := fun z => ⟨interior _,isOpen_interior,
    L.incident_neighborhood full z,(L.inj_incident tr r z).mono interior_subset⟩
  let b : ↥(L.incident B x) := ⟨x,interior_subset (L.incident_neighborhood full x)⟩
  have hy : (e b).val ∈ interior (L.localTarget B x) := by rw [proj]; exact hx
  obtain ⟨u,mem,eq⟩ := chart_at_section r.cont li cs sec (e b) hy
  have same : s (e b) = x := congrArg Subtype.val (e.symm_apply_apply b)
  rw [same] at mem
  exact ⟨u,mem,eq⟩

theorem graph_charts (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) : IsLocalHomeomorphOn r.q (range (B.f ∘ L.graph)) := by
  rintro _ ⟨z,rfl⟩
  apply L.chart_strict full tr r
  rw [Function.comp_apply,r.proj]
  exact L.target_open_at_graph B z

/-- Every level is locally homeomorphic to a union of incident
truncated stars. At each point along the lifted disk the target of
the local chart contains a full neighborhood in the original space. -/
structure Last (B : Stage ↥L.block) : Prop where
  full : Full B
  terminal : ∀ p : ConnectedCover B.X, ¬ p.Two
  tracks : Tracks (coincidences (imageStage L.stage) L.cell) B

theorem locally_injective (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B) (r : Projection L.stage B) :
    IsLocallyInjective r.q :=
  fun x => ⟨interior (L.incident B x),isOpen_interior,L.incident_neighborhood full x,
    (L.inj_incident tr r x).mono interior_subset⟩

variable {L}

theorem Last.connected (h : L.Last B) (cf : Continuous f) :
    ConnectedSpace B.X := by
  letI := L.contractible cf
  exact Function.Surjective.connectedSpace h.full B.cf

end
end WeakSakuma.StarGraph
end
end

/-! ## SurfaceGlue -/
section


/-!
# Realizing the surface induction by embeddings

We realize a disk with both its support and boundary prescribed. Two
disks may be joined along any common embedded closed arc. We
construct parametrizations of both boundaries extending that arc. Reparametrization by coning on each disk
makes the maps match on the joining arc. Injectivity is checked on the
whole union, including the endpoints.
-/

@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function Metric
noncomputable section

variable {X : Type*} [TopologicalSpace X]

namespace HalfSquare

abbrev Box := ↥(closedBall (0 : ℝ × ℝ) 1)
abbrev Rim := ↥(sphere (0 : ℝ × ℝ) 1)
abbrev Side := ↥(Icc (-1 : ℝ) 1)

def edge (r : Rim) : Box := ⟨r.val,sphere_subset_closedBall r.property⟩

theorem edge_emb : IsEmbedding edge :=
  (IsEmbedding.subtypeVal (p := fun x => x ∈ closedBall (0 : ℝ × ℝ) 1)).of_comp_iff.mp
    IsEmbedding.subtypeVal

theorem square_disk :
    ∃ e : StandardDisk ≃ₜ Box, ∀ s, e (diskBoundary s) = edge (square s) := by
  obtain ⟨e,b⟩ := radial_model square
  refine ⟨e,fun s => (b (s,0)).trans ?_⟩
  exact Subtype.ext (by simp [radiusPoint,edge])

theorem bounds {p : ℝ × ℝ} :
    p ∈ closedBall (0 : ℝ × ℝ) 1 ↔ |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]

theorem norm_side (p : Box) :
    ‖p.val‖ = 1 ↔ |p.val.1| = 1 ∨ |p.val.2| = 1 := by
  obtain ⟨a,b⟩ := bounds.mp p.property
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [le_antisymm_iff,max_le_iff,le_max_iff,a,b,true_and]

def bottom (x : Side) : Rim :=
  ⟨(x.val,-1),by
    rw [mem_sphere,dist_zero_right,Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_neg,abs_one,max_eq_right (abs_le.mpr x.property)]⟩

def outer : Set Rim := {r | |r.val.1| = 1 ∨ r.val.2 = 1}

def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

/-- Read a vertical side as the unit interval, in increasing order. -/
private theorem to_unit {x : ℝ} (m : |x| ≤ 1) : (1+x)/2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨l,r⟩ := abs_le.mp m
  exact ⟨div_nonneg (neg_le_iff_add_nonneg'.mp l) zero_le_two,
    (div_le_iff₀ two_pos).mpr (by rw [one_mul,← one_add_one_eq_two]; exact add_le_add le_rfl r)⟩

theorem to_side {x : ℝ} (m : x ∈ Icc (0:ℝ) 1) : |2*x-1| ≤ 1 := by
  rw [abs_le,two_mul]
  exact ⟨neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left (add_nonneg m.1 m.1)),
    sub_le_iff_le_add.mpr (add_le_add m.2 m.2)⟩

def side (t : I) : Side := ⟨2*t.val-1,abs_le.mp (to_side t.property)⟩

theorem side_cont : Continuous side :=
  ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _

theorem side_bij : Bijective side := by
  constructor
  · intro x y e
    have eq : 2*x.val-1 = 2*y.val-1 := congrArg Subtype.val e
    exact Subtype.ext (mul_left_cancel₀ two_ne_zero (sub_left_inj.mp eq))
  intro x
  refine ⟨⟨_,to_unit (abs_le.mpr x.property)⟩,Subtype.ext ?_⟩
  dsimp [side]
  rw [mul_div_cancel₀ _ two_ne_zero,add_sub_cancel_left]

private theorem half_bounds (p : Box) : (1+p.val.2)/2 ∈ Icc (0:ℝ) 1 :=
  to_unit (bounds.mp p.property).2

def half (b : Bool) (p : Box) : Box :=
  ⟨(p.val.1,sign b * ((1+p.val.2)/2)),bounds.mpr ⟨(bounds.mp p.property).1,by
    dsimp only
    rw [abs_mul,sign_abs,one_mul,abs_of_nonneg (half_bounds p).1]
    exact (half_bounds p).2⟩⟩

theorem half_cont (b : Bool) : Continuous (half b) :=
  (continuous_subtype_val.fst.prodMk (continuous_const.mul
    ((continuous_const.add continuous_subtype_val.snd).div_const (2:ℝ)))).subtype_mk _

theorem half_inj (b : Bool) : Injective (half b) := by
  intro p q eq
  apply Subtype.ext
  apply Prod.ext
  · have a := congrArg (fun z : Box => z.val.1) eq
    exact a
  have e := congrArg (fun z : Box => z.val.2) eq
  have ne : sign b ≠ 0 := abs_ne_zero.mp (by rw [sign_abs]; exact one_ne_zero)
  simpa only [half,mul_right_inj' ne,div_left_inj₀ (two_ne_zero : (2:ℝ) ≠ 0),add_right_inj] using e

theorem half_bottom (x : Side) :
    half true (edge (bottom x)) = half false (edge (bottom x)) := by
  apply Subtype.ext
  simp [half,edge,bottom]

theorem half_meet {p q : Box} (eq : half true p = half false q) :
    ∃ x, p = edge (bottom x) ∧ q = edge (bottom x) := by
  obtain ⟨a,b⟩ := bounds.mp p.property
  have e : (1+p.val.2)/2 = -((1+q.val.2)/2) := by
    simpa only [half,sign,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul] using
      congrArg (fun z : Box => z.val.2) eq
  have zero := (half_bounds p).1.antisymm (e.le.trans (neg_nonpos.mpr (half_bounds q).1))
  rw [eq_comm,div_eq_zero_iff,or_iff_left two_ne_zero,add_eq_zero_iff_neg_eq] at zero
  let x : Side := ⟨p.val.1,abs_le.mp a⟩
  have hp : p = edge (bottom x) := Subtype.ext (Prod.ext rfl zero.symm)
  exact ⟨x,hp,half_inj false (eq.symm.trans ((congrArg (half true) hp).trans (half_bottom _)))⟩

theorem half_cover (p : Box) : ∃ b q, half b q = p := by
  obtain ⟨x,y⟩ := bounds.mp p.property
  obtain ⟨b,h⟩ : ∃ b, sign b * |p.val.2| = p.val.2 := by
    rcases le_total 0 p.val.2 with h|h
    · exact ⟨true,by simp [sign,abs_of_nonneg h]⟩
    exact ⟨false,by simp [sign,abs_of_nonpos h]⟩
  refine ⟨b,⟨(p.val.1,2*|p.val.2|-1),bounds.mpr ⟨x,to_side ⟨abs_nonneg _,y⟩⟩⟩,Subtype.ext (Prod.ext rfl ?_)⟩
  simpa [half] using h

theorem on_outer (b : Bool) (p : Box) :
    ‖(half b p).val‖ = 1 ↔ ∃ r ∈ outer, edge r = p := by
  have e : |(half b p).val.2| = (1+p.val.2)/2 := by
    dsimp only [half]
    rw [abs_mul,sign_abs,one_mul,abs_of_nonneg (half_bounds p).1]
  rw [norm_side,e]
  have h : (1+p.val.2)/2 = 1 ↔ p.val.2 = 1 := by
    rw [div_eq_iff two_ne_zero,one_mul,← one_add_one_eq_two,add_right_inj]
  rw [h]
  change (|p.val.1| = 1 ∨ p.val.2 = 1) ↔ _
  constructor
  · intro z
    have h' : p.val ∈ sphere (0 : ℝ × ℝ) 1 := by
      rw [mem_sphere,dist_zero_right,norm_side]
      exact z.imp_right fun v => by rw [v,abs_one]
    exact ⟨⟨p.val,h'⟩,z,rfl⟩
  rintro ⟨r,h',rfl⟩
  exact h'

/-- The two copies of a square are identified over their bottom sides only. -/
theorem paste [T2Space X] (u v : Box → X) (cu : Continuous u) (cv : Continuous v)
    (iu : Injective u) (iv : Injective v)
    (seam : ∀ x, u (edge (bottom x)) = v (edge (bottom x)))
    (cross : ∀ p q, u p = v q → ∃ x, p = edge (bottom x) ∧ q = edge (bottom x)) :
    ∃ f : Box → X, IsClosedEmbedding f ∧
      (∀ p, f (half true p) = u p) ∧ (∀ p, f (half false p) = v p) := by
  let P : C(Box ⊕ Box, Box) := ⟨Sum.elim (half true) (half false),
    continuous_sum_dom.mpr ⟨half_cont true,half_cont false⟩⟩
  let K : C(Box ⊕ Box, X) := ⟨Sum.elim u v,continuous_sum_dom.mpr ⟨cu,cv⟩⟩
  have surj : Surjective P := by
    intro x
    obtain ⟨b,q,rfl⟩ := half_cover x
    cases b
    · exact ⟨.inr q,rfl⟩
    exact ⟨.inl q,rfl⟩
  have both (p q) : half true p = half false q ↔ u p = v q := by
    constructor
    · intro e
      obtain ⟨x,rfl,rfl⟩ := half_meet e
      exact seam x
    intro e
    obtain ⟨x,rfl,rfl⟩ := cross p q e
    exact half_bottom x
  have iff (p q) : P p = P q ↔ K p = K q := by
    cases p <;> cases q
    · exact (half_inj true).eq_iff.trans iu.eq_iff.symm
    · exact both _ _
    · exact eq_comm.trans ((both _ _).trans eq_comm)
    exact (half_inj false).eq_iff.trans iv.eq_iff.symm
  obtain ⟨f,h,e⟩ := embed_image P K surj iff
  exact ⟨f,h,fun p => e (.inl p),fun p => e (.inr p)⟩

end HalfSquare
open HalfSquare

/-- The closed standard 2-simplex in the plane. -/
abbrev Simplex := ↥{w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}

def sides : Set Simplex := {w | w.val.1 = 0 ∨ w.val.2 = 0 ∨ w.val.1+w.val.2 = 1}

variable {X : Type*} [TopologicalSpace X]

namespace HalfSquare

/-- The two affine pieces along the rising diagonal map the fourth
corner to the midpoint of the hypotenuse. -/
def triCoord (p : ℝ × ℝ) :=
  ((2*p.1 + 1 - min p.1 p.2)/4, (2*p.2 + 1 - min p.1 p.2)/4)

def boxCoord (w : ℝ × ℝ) :=
  (2*(w.1 + min w.1 w.2)-1,2*(w.2 + min w.1 w.2)-1)

/-- The lower coordinate and the sum encode the two extreme
coordinates of the square. These formulas hold on both pieces. -/
private theorem tri_limits (p : ℝ × ℝ) :
    min (triCoord p).1 (triCoord p).2 = (1 + min p.1 p.2)/4 ∧
    (triCoord p).1 + (triCoord p).2 = (1 + max p.1 p.2)/2 := by
  dsimp only [triCoord]
  rw [min_div_div_right (by norm_num : (0:ℝ) ≤ 4), min_sub_sub_right,
    min_add_add_right, ← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · rw [two_mul,add_right_comm,add_sub_cancel_right,add_comm]
  rw [← sub_eq_iff_eq_add'.mpr (min_add_max p.1 p.2).symm]
  ring

def tri (p : Box) : Simplex :=
  ⟨triCoord p.val,by
    obtain ⟨a,b⟩ := bounds.mp p.property
    obtain ⟨l,u⟩ := abs_le.mp a
    obtain ⟨k,v⟩ := abs_le.mp b
    obtain ⟨e,f⟩ := tri_limits p.val
    have m : 0 ≤ min (triCoord p.val).1 (triCoord p.val).2 := by
      rw [e]
      exact div_nonneg (neg_le_iff_add_nonneg'.mp (le_min l k)) (by norm_num)
    refine ⟨(le_min_iff.mp m).1,(le_min_iff.mp m).2,?_⟩
    rw [f]
    exact (to_unit (abs_le.mpr ⟨l.trans (le_max_left ..),max_le u v⟩)).2⟩

def box (w : Simplex) : Box :=
  ⟨boxCoord w.val,by
    obtain ⟨a,b,c⟩ := w.property
    have d := le_min a b
    apply bounds.mpr
    exact ⟨to_side ⟨add_nonneg a d,(add_le_add le_rfl (min_le_right _ _)).trans c⟩,
      to_side ⟨add_nonneg b d,(add_comm _ _).le.trans ((add_le_add (min_le_left _ _) le_rfl).trans c)⟩⟩⟩

theorem tri_left : LeftInverse box tri := by
  intro p
  apply Subtype.ext
  dsimp only [box,boxCoord,tri]
  rw [(tri_limits _).1]
  apply Prod.ext <;> dsimp [triCoord] <;> ring

theorem tri_right : RightInverse box tri := by
  intro w
  apply Subtype.ext
  dsimp only [box,tri,boxCoord,triCoord]
  rw [min_sub_sub_right,← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),min_add_add_right]
  apply Prod.ext <;> dsimp <;> ring

theorem tri_cont : Continuous tri := by
  unfold tri triCoord
  fun_prop

theorem tri_edge (p : Box) : tri p ∈ sides ↔ ‖p.val‖ = 1 := by
  obtain ⟨a,b⟩ := bounds.mp p.property
  obtain ⟨l,u⟩ := abs_le.mp a
  obtain ⟨k,v⟩ := abs_le.mp b
  rw [norm_side,abs_eq (by norm_num : 0 ≤ (1:ℝ)),abs_eq (by norm_num : 0 ≤ (1:ℝ))]
  obtain ⟨e,f⟩ := tri_limits p.val
  have h := (tri p).property
  have m : min (triCoord p.val).1 (triCoord p.val).2 = 0 ↔
      (tri p).val.1 = 0 ∨ (tri p).val.2 = 0 := by
    change _ ↔ (triCoord p.val).1 = 0 ∨ (triCoord p.val).2 = 0
    simp only [le_antisymm_iff,min_le_iff,le_min_iff,show 0 ≤ (triCoord p.val).1 from h.1,
      show 0 ≤ (triCoord p.val).2 from h.2.1,and_true]
  change (tri p).val.1 = 0 ∨ (tri p).val.2 = 0 ∨
    (triCoord p.val).1 + (triCoord p.val).2 = 1 ↔ _
  rw [← or_assoc,← m,e,f,div_eq_zero_iff,div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
  rw [add_eq_zero_iff_neg_eq, show (1:ℝ)*2 = 1+1 by norm_num, add_right_inj]
  simp only [show (4:ℝ) ≠ 0 by norm_num,or_false,le_antisymm_iff,min_le_iff,le_min_iff,
    le_max_iff,max_le_iff,l,k,u,v,and_true,true_and]
  tauto

end HalfSquare

variable {X : Type*} [TopologicalSpace X]

namespace HalfSquare

/-- A real lift which traverses exactly one period in increasing order
induces a homeomorphism of the circle. -/
theorem one_turn {F : ℝ → ℝ} (cf : Continuous F) (mono : StrictMonoOn F (Icc 0 1))
    (ends : F 1 = F 0 + 1) :
    ∃ g : T ≃ₜ T, ∀ x ∈ Ico (0 : ℝ) 1, g (modOne x) = modOne (F x) := by
  let h := AddCircle.liftIco (1 : ℝ) 0 (modOne ∘ F)
  have ch : Continuous h := by
    apply AddCircle.liftIco_zero_continuous _ (modOne_cont.comp cf).continuousOn
    have one : modOne 1 = 0 := by simpa using modOne_integer 1
    simp [ends,modOne_add,one]
  have eh (x) (hx : x ∈ Ico (0 : ℝ) 1) : h (modOne x) = modOne (F x) :=
    AddCircle.liftIco_zero_coe_apply (f := modOne ∘ F) hx
  have bounded {x} (hx : x ∈ Ico (0 : ℝ) 1) : F x ∈ Ico (F 0) (F 0 + 1) := by
    rw [← ends]
    exact mono.image_Ico_subset (mem_image_of_mem _ hx)
  have inj : Injective h := by
    intro s t e
    obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico s
    obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico t
    have eq : modOne (F x) = modOne (F y) := (eh x hx).symm.trans (e.trans (eh y hy))
    have E := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bounded hx) (bounded hy)).mp eq
    rw [mono.injOn ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ E]
  have surj : Surjective h := by
    intro s
    let z := AddCircle.equivIco 1 (F 0) s
    have hz : z.val ∈ Ico (F 0) (F 1) := by rw [ends]; exact z.property
    obtain ⟨t,ht,e⟩ := intermediate_value_Ico zero_le_one cf.continuousOn hz
    refine ⟨modOne t,?_⟩
    rw [eh t ht,e]
    exact AddCircle.coe_equivIco
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨inj,surj⟩) ch,eh⟩

theorem quarter_mem (t : I) : t.val/4 ∈ Ico (0:ℝ) 1 ∧ t.val/4 ≤ 1/4 := by
  have m := div_le_div_of_nonneg_right t.property.2 (by norm_num : (0:ℝ) ≤ 4)
  exact ⟨⟨div_nonneg t.property.1 (by norm_num),m.trans_lt (by norm_num)⟩,m⟩

private theorem increasing_out {a : I → ℝ} (ca : Continuous a) (ma : StrictMono a)
    (inj : Injective (modOne ∘ a)) :
    ∃ g : T ≃ₜ T, (∀ t : I, g (modOne (t.val/4)) = modOne (a t)) ∧
      ∃ A B : ℝ, ∀ x ∈ Ioo (1/4:ℝ) 1, g (modOne x) = modOne (A + B*x) := by
  have gap : a 1 < a 0 + 1 := by
    by_contra! big
    obtain ⟨t,e⟩ := intermediate_value_univ 0 1 ca (show a 0 + 1 ∈ Icc (a 0) (a 1) from
      ⟨le_add_of_nonneg_right zero_le_one,big⟩)
    have one : modOne 1 = 0 := by simpa using modOne_integer 1
    have ht : t = 0 := inj (by simp [e,modOne_add,one])
    rw [ht] at e
    exact one_ne_zero (add_eq_left.mp e.symm)
  let c := (a 0 + 1 - a 1)/3
  have pos : 0 < c := div_pos (sub_pos.mpr gap) (by norm_num)
  let quarter := fun x : ℝ => projIcc (0:ℝ) 1 zero_le_one (4*x)
  have right {x} (h : 1 ≤ 4*x) : quarter x = 1 := projIcc_of_right_le _ h
  let F := fun x : ℝ => a (quarter x) + max (4*x-1) 0 * c
  have cf : Continuous F :=
    (ca.comp (continuous_projIcc.comp (continuous_const.mul continuous_id'))).add (by fun_prop)
  have left (t : I) : F (t.val/4) = a t := by
    unfold F
    unfold quarter
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),projIcc_of_mem _ t.property,
      max_eq_right (sub_nonpos.mpr t.property.2),zero_mul,add_zero]
  have ends : F 1 = F 0 + 1 := by
    have e : F 0 = a 0 := by simpa using left 0
    have q := right (x := 1) (by norm_num)
    rw [e]
    unfold F c
    rw [q,max_eq_left (by norm_num)]
    ring
  have mono : StrictMonoOn F (Icc 0 1) := by
    intro x hx y _ lt
    have xy := mul_lt_mul_of_pos_left lt (by norm_num : (0:ℝ) < 4)
    rcases lt_or_ge (4*x) 1 with l|l
    · apply add_lt_add_of_lt_of_le
      · apply ma
        change (projIcc _ _ _ (4*x)).val < (projIcc _ _ _ (4*y)).val
        rw [projIcc_of_mem _ ⟨mul_nonneg (by norm_num) hx.1,l.le⟩]
        exact lt_max_of_lt_right (lt_min l xy)
      exact mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_right xy.le _) le_rfl) pos.le
    unfold F
    rw [right l,right (l.trans xy.le),max_eq_left (sub_nonneg.mpr l),
      max_eq_left (sub_nonneg.mpr (l.trans xy.le))]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right xy _) pos) _
  obtain ⟨g,hg⟩ := one_turn cf mono ends
  refine ⟨g,fun t => ?_,a 1-c,4*c,?_⟩
  · rw [hg _ (quarter_mem t).1,left]
  rintro x ⟨hx,hx'⟩
  have b := (div_lt_iff₀' (by norm_num : (0:ℝ) < 4)).mp hx
  rw [hg x ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans hx.le,hx'⟩]
  unfold F
  rw [right b.le,max_eq_left (sub_nonneg.mpr b.le),sub_mul,one_mul,
    sub_add_eq_add_sub,← add_sub_assoc,mul_right_comm]

theorem arc_extension {u : I → T} (cu : Continuous u) (iu : Injective u) :
    ∃ g : T ≃ₜ T, (∀ t : I, g (modOne (t.val/4)) = u t) ∧
      ∃ A B : ℝ, ∀ x ∈ Ioo (1/4:ℝ) 1, g (modOne x) = modOne (A + B*x) := by
  obtain ⟨a,ca,ha⟩ := real_lift u cu
  have inj : Injective (modOne ∘ a) := (show modOne ∘ a = u from funext ha).symm ▸ iu
  rcases ca.strictMono_of_inj (fun _ _ h => inj (congrArg modOne h)) with m|m
  · obtain ⟨g,e,h⟩ := increasing_out ca m inj
    exact ⟨g,fun t => (e t).trans (ha t),h⟩
  have neg (x : ℝ) : modOne (-x) = -modOne x := AddCircle.coe_neg _
  have mi : StrictMono (fun t => -a t) := fun _ _ e => neg_lt_neg (m e)
  have ni : Injective (modOne ∘ (fun t => -a t)) := by
    intro s t e
    apply inj
    simpa only [comp_apply,neg,neg_inj] using e
  obtain ⟨g,e,A,B,h⟩ := increasing_out ca.neg mi ni
  refine ⟨g.trans (Homeomorph.neg T),fun t => ?_,-A,-B,?_⟩
  · change -g (modOne (t.val/4)) = u t
    rw [e,Pi.neg_apply,neg,neg_neg,ha]
  intro x hx
  change -g (modOne x) = _
  rw [h x hx,← neg]
  congr 1
  ring

/-- The antipodal map sends the first side of the square to the bottom. -/
def start : T ≃ₜ Rim := square.trans (Homeomorph.neg Rim)

theorem start_side (t : I) : start (modOne (t.val/4)) = bottom (side t) := by
  apply Subtype.ext
  obtain ⟨m,q⟩ := quarter_mem t
  have h := Ico_subset_Icc_self m
  change -(square (modOne (t.val/4))).val = (2*t.val-1,-1)
  unfold modOne
  rw [square_apply h,squareParam,ite_eq_left q]
  exact Prod.ext (by dsimp; ring) rfl

def inside : Set Side := {x | |x.val| < 1}

theorem outer_eq : outer = univ \ bottom '' inside := by
  ext r
  simp only [mem_sdiff,mem_univ,true_and]
  constructor
  · rintro h ⟨x,hx,rfl⟩
    change |x.val| = 1 ∨ (-1:ℝ) = 1 at h
    exact h.elim (ne_of_lt hx) (by norm_num)
  intro h
  by_contra bad
  change ¬ (|r.val.1| = 1 ∨ r.val.2 = 1) at bad
  obtain ⟨a,b⟩ := not_or.mp bad
  have sideR : |r.val.1| = 1 ∨ |r.val.2| = 1 := by
    apply (norm_side (edge r)).mp
    simpa only [mem_sphere,dist_zero_right] using! r.property
  have y := ((abs_eq (zero_le_one : (0:ℝ) ≤ 1)).mp (sideR.resolve_left a)).resolve_left b
  have x : |r.val.1| ≤ 1 := (bounds.mp (edge r).property).1
  exact h ⟨⟨r.val.1,abs_le.mp x⟩,lt_of_le_of_ne x a,Subtype.ext (Prod.ext rfl y.symm)⟩

theorem outer_image {a : Rim → X} (ea : IsEmbedding a) :
    a '' outer = range a \ (a ∘ bottom) '' inside := by
  rw [outer_eq,image_sdiff ea.injective,image_univ,image_image]
  rfl

end HalfSquare

/-- Intrinsic data for a gluing. The part to remove from the union
of boundaries is the open arc, so both endpoints are retained. -/
structure ArcData (U B V D R : Set X) where
  arc : Side → X
  emb : IsEmbedding arc
  meet : U ∩ V = range arc
  shared : range arc ⊆ B ∩ D
  result : R = (B ∪ D) \ arc '' inside

/-! ## Realizations from simplex labels

The label of a point records the vertices of the unique open simplex
containing it. A piece is specified by a collection of labels. Apart
from a chart on each triangle, all the compatibility conditions below
are equalities or inclusions of collections of labels.
-/
namespace Simplicial
variable {Vtx : Type*} {a b c : Vtx} {mark : X → Set Vtx}

/-- The three vertices, three edges, and the face. -/
def face (a b c : Vtx) : Set (Set Vtx) :=
  {s | s.Nonempty ∧ s ⊆ {a,b,c}}

/-- The two vertices and the open edge. -/
def line (b c : Vtx) : Set (Set Vtx) :=
  {s | s.Nonempty ∧ s ⊆ {b,c}}

def rimCells (a b c : Vtx) := line a b ∪ line a c ∪ line b c

/-- A true value selects the two legs, a false value the hypotenuse.
Both choices have endpoints at b and c. -/
def seamCells (legs : Bool) (a b c : Vtx) :=
  if legs then line a b ∪ line a c else line b c

def ends (b c : Vtx) : Set (Set Vtx) := {{b},{c}}

theorem rim_sub : rimCells a b c ⊆ face a b c := by
  rintro s ((⟨h,k⟩|⟨h,k⟩)|⟨h,k⟩) <;> refine ⟨h,k.trans ?_⟩ <;>
    simp [insert_subset_iff]

theorem seam_sub (legs : Bool) : seamCells legs a b c ⊆ rimCells a b c := by
  cases legs
  · exact subset_union_right
  exact subset_union_left

/-- A closed triangle with its barycentric labels. No parametrizations
of shared subarcs or of whole surfaces occur in this definition. -/
structure Chart (mark : X → Set Vtx) (a b c : Vtx) where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  f : Simplex → X
  emb : IsEmbedding f
  image : range f = mark ⁻¹' face a b c
  labels : ∀ w i, i ∈ mark (f w) ↔
    (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨
    (i = b ∧ w.val.1 ≠ 0) ∨ (i = c ∧ w.val.2 ≠ 0)

namespace Chart
variable (t : Chart mark a b c)

theorem mem (w : Simplex) : mark (t.f w) ∈ face a b c :=
  show t.f w ∈ mark ⁻¹' face a b c by rw [← t.image]; exact mem_range_self _

theorem step (w : Simplex) :
    (mark (t.f w) ∈ line a b ↔ w.val.2 = 0) ∧
    (mark (t.f w) ∈ line a c ↔ w.val.1 = 0) ∧
    (mark (t.f w) ∈ line b c ↔ w.val.1 + w.val.2 = 1) := by
  have z := (t.mem w).1
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    by_contra ne
    have bad := h.2 ((t.labels w c).mpr (.inr (.inr ⟨rfl,ne⟩)))
    simp [t.ac.symm,t.bc.symm] at bad
  · intro h
    refine ⟨z,fun i hi => ?_⟩
    rw [t.labels] at hi
    simp only [h,ne_eq,not_true_eq_false,and_false,or_false] at hi
    exact hi.imp And.left And.left
  · intro h
    by_contra ne
    have bad := h.2 ((t.labels w b).mpr (.inr (.inl ⟨rfl,ne⟩)))
    simp [t.ab.symm,t.bc] at bad
  · intro h
    refine ⟨z,fun i hi => ?_⟩
    rw [t.labels] at hi
    simp only [h,ne_eq,not_true_eq_false,and_false,false_or] at hi
    exact hi.imp And.left And.left
  · intro h
    by_contra ne
    have bad := h.2 ((t.labels w a).mpr (.inl ⟨rfl,ne⟩))
    simp [t.ab,t.ac] at bad
  intro h
  refine ⟨z,fun i hi => ?_⟩
  rw [t.labels] at hi
  simp only [h,ne_eq,not_true_eq_false,and_false,false_or] at hi
  exact hi.imp And.left And.left

theorem rim (w : Simplex) : mark (t.f w) ∈ rimCells a b c ↔ w ∈ sides := by
  obtain ⟨h,k,l⟩ := t.step w
  simp only [rimCells,mem_union,h,k,l,sides,mem_ofPred_eq,or_assoc]
  exact or_left_comm

theorem preimage {L : Set (Set Vtx)} (sub : L ⊆ face a b c) {U : Set Simplex}
    (h : ∀ w, mark (t.f w) ∈ L ↔ w ∈ U) : t.f '' U = mark ⁻¹' L := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (h w).mpr hw
  intro hx
  have hf : x ∈ range t.f := by rw [t.image]; exact sub hx
  obtain ⟨w,rfl⟩ := hf
  exact ⟨w,(h w).mp hx,rfl⟩

end Chart

/-- The same coordinate, x minus y, parametrizes either path from c to b. -/
def path (legs : Bool) (s : Side) : Simplex :=
  ⟨if legs then (max s.val 0,max (-s.val) 0) else ((1+s.val)/2,(1-s.val)/2),by
    cases legs
    · dsimp
      exact ⟨div_nonneg (neg_le_iff_add_nonneg'.mp s.property.1) zero_le_two,
        div_nonneg (sub_nonneg.mpr s.property.2) zero_le_two,
        by rw [← add_div,add_add_sub_cancel,add_self_div_two]⟩
    exact ⟨le_max_right _ _,le_max_right _ _,
      (posPart_add_negPart s.val).le.trans (abs_le.mpr s.property)⟩⟩

theorem path_cont (legs : Bool) : Continuous (path legs) := by
  cases legs <;> unfold path <;> dsimp <;> fun_prop

theorem path_diff (legs : Bool) (s : Side) :
    (path legs s).val.1 - (path legs s).val.2 = s.val := by
  cases legs
  · dsimp [path]; rw [← sub_div,add_sub_sub_cancel,add_self_div_two]
  exact posPart_sub_negPart s.val

theorem path_inj (legs : Bool) : Injective (path legs) := by
  intro x y e
  apply Subtype.ext
  rw [← path_diff legs x,e,path_diff]

theorem path_range (legs : Bool) (w : Simplex) :
    w ∈ range (path legs) ↔
    if legs then w.val.1 = 0 ∨ w.val.2 = 0 else w.val.1 + w.val.2 = 1 := by
  constructor
  · rintro ⟨s,rfl⟩
    cases legs
    · dsimp [path]; rw [← add_div,add_add_sub_cancel,add_self_div_two]
    dsimp [path]
    rcases le_total 0 s.val with h|h
    · exact .inr (max_eq_right (neg_nonpos.mpr h))
    exact .inl (max_eq_right h)
  intro h
  obtain ⟨l,u,b⟩ := w.property
  have k : |w.val.1-w.val.2| ≤ 1 := (abs_sub w.val.1 w.val.2).trans (by rw [abs_of_nonneg l,abs_of_nonneg u]; exact b)
  refine ⟨⟨w.val.1-w.val.2,abs_le.mp k⟩,Subtype.ext ?_⟩
  cases legs
  · dsimp at h
    dsimp [path]
    have e (x y : ℝ) (p : x+y=1) : ((1+(x-y))/2,(1-(x-y))/2) = (x,y) := by
      rw [← p,add_add_sub_cancel,add_self_div_two,
        add_sub_sub_cancel,add_self_div_two]
    exact e _ _ h
  dsimp [path]
  dsimp at h
  rcases h with e|e
  · apply Prod.ext <;> simp [e,max_eq_left u,max_eq_right (neg_nonpos.mpr u)]
  apply Prod.ext <;> simp [e,max_eq_left l,max_eq_right (neg_nonpos.mpr l)]

namespace Chart
variable (t : Chart mark a b c)

theorem path_image (legs : Bool) :
    range (t.f ∘ path legs) = mark ⁻¹' seamCells legs a b c := by
  rw [range_comp]
  apply t.preimage ((seam_sub legs).trans rim_sub)
  intro w
  obtain ⟨h,k,l⟩ := t.step w
  rw [path_range]
  cases legs <;> simp [seamCells,h,k,l,or_comm]

/-- On either arc the marked endpoints have difference coordinate ±1. -/
theorem path_ends (legs : Bool) (s : Side) :
    mark (t.f (path legs s)) ∈ ends b c ↔ |s.val| = 1 := by
  obtain ⟨x,y,r⟩ := t.step (path legs s)
  have h := path_diff legs s
  constructor
  · rintro (e|e)
    · change mark (t.f (path legs s)) = {b} at e
      have u := x.mp (by rw [e]; simp [line])
      have a := r.mp (by rw [e]; simp [line])
      rw [u,add_zero] at a
      rw [← h,u,sub_zero,a,abs_one]
    change mark (t.f (path legs s)) = {c} at e
    have u := y.mp (by rw [e]; simp [line])
    have a := r.mp (by rw [e]; simp [line])
    rw [u,zero_add] at a
    rw [← h,u,zero_sub,a,abs_neg,abs_one]
  intro e
  rcases (abs_eq zero_le_one).mp e with i|i
  · left
    ext j
    rw [t.labels]
    cases legs <;> norm_num [path,i]
  right
  ext j
  rw [t.labels]
  cases legs <;> norm_num [path,i]

theorem inside_image (legs : Bool) : (t.f ∘ path legs) '' inside =
    mark ⁻¹' (seamCells legs a b c \ ends b c) := by
  rw [preimage_sdiff,← t.path_image,← image_univ,← image_sdiff_preimage]
  apply congrArg (Set.image _)
  ext s
  simp only [inside,mem_ofPred_eq,mem_sdiff,mem_univ,true_and,mem_preimage,comp_apply,t.path_ends]
  exact (abs_le.mpr s.property).lt_iff_ne

/-- Incidences sufficient for a simplicial join. All three conditions
are stated on sets of cells, with the endpoints explicitly retained. -/
structure Join (legs : Bool) (a b c : Vtx) (A E F G H : Set (Set Vtx)) : Prop where
  common : A ∩ F = seamCells legs a b c
  onBoundary : seamCells legs a b c ⊆ E ∩ G
  remaining : H = (E ∪ G) \ (seamCells legs a b c \ ends b c)

def arcData {legs : Bool} {A E F G H : Set (Set Vtx)} (t : Chart mark a b c)
    (j : Join legs a b c A E F G H) :
    ArcData (mark ⁻¹' A) (mark ⁻¹' E) (mark ⁻¹' F) (mark ⁻¹' G) (mark ⁻¹' H) where
  arc := t.f ∘ path legs
  emb := t.emb.comp ((path_cont legs).isClosedEmbedding (path_inj legs)).isEmbedding
  meet := by rw [t.path_image,← preimage_inter,j.common]
  shared := by rw [t.path_image]; exact preimage_mono j.onBoundary
  result := by rw [t.inside_image,j.remaining]; rfl

end Chart
end Simplicial

end
end WeakSakuma.Terminal
end
end

/-! ## BoundaryPush -/
section


/-!
# Pushing a disk off a boundary while fixing its rim

A chart is a closed box. Its bottom face lies on the boundary and the
other points lie off the boundary. We use only the interior of the image
in the ambient space. A protected closed set may meet the face in any
closed subset. Its preimage is among the points kept fixed, so no
choice of straightening coordinates along a prescribed curve is needed.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function Metric
noncomputable section

variable {X : Type*} [TopologicalSpace X]

namespace BoundaryPush

variable [T2Space X]

/-- The extension is an embedding because both image pieces are
closed and the fixed part of the chart contains its frontier. -/
theorem extend_box {D : Type*} [TopologicalSpace D] [CompactSpace D]
    {j : D → X} (ej : IsEmbedding j)
    {r : D → D} (cr : Continuous r) (ir : Injective r)
    (front : ∀ p, j p ∉ interior (range j) → r p = p) :
    ∃ g : X → X, IsClosedEmbedding g ∧ (∀ p, g (j p) = j (r p)) ∧
      ∀ x, x ∉ interior (range j) → g x = x := by
  let g : X → X := extend j (j ∘ r) id
  have inBox (p) : g (j p) = j (r p) := ej.injective.extend_apply _ _ p
  have out (x) (h : x ∉ interior (range j)) : g x = x := by
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inBox,front p h]
    exact extend_apply' (f := j) (j ∘ r) id x a
  have closedBox := (isCompact_range ej.continuous).isClosed
  have outside : EqOn g id (interior (range j))ᶜ := fun x hx => out x hx
  have onBox : ContinuousOn g (range j) := by
    rw [← image_univ,ej.isInducing.continuousOn_image_iff,show g ∘ j = j ∘ r from funext inBox]
    exact (ej.continuous.comp cr).continuousOn
  have cg : Continuous g := by
    have off := continuous_id.continuousOn.congr outside
    have union : range j ∪ (interior (range j))ᶜ = univ :=
      Set.eq_univ_of_forall fun x => (em (x ∈ interior (range j))).imp_left (fun h => interior_subset h)
    rw [← continuousOn_univ,← union]
    exact onBox.union_of_isClosed off closedBox isOpen_interior.isClosed_compl
  have mem (x) : g x ∈ range j ↔ x ∈ range j := by
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inBox]
      exact iff_of_true (mem_range_self _) (mem_range_self _)
    rw [out _ (fun h => a (interior_subset h))]
  have inj : Injective g := by
    intro x y e
    have iff : x ∈ range j ↔ y ∈ range j := by rw [← mem,← mem y,e]
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      obtain ⟨q,rfl⟩ := iff.mp (mem_range_self p)
      rw [inBox,inBox] at e
      exact congrArg j (ir (ej.injective e))
    rw [out x (fun h => a (interior_subset h)),
      out y (fun h => a (iff.mpr (interior_subset h)))] at e
    exact e
  have closed : IsClosedMap g := by
    intro A ca
    have split : A = (A ∩ range j) ∪ (A \ interior (range j)) := by
      ext x
      simp only [mem_union,mem_inter_iff,mem_sdiff]
      have : x ∈ interior (range j) → x ∈ range j := fun h => interior_subset h
      tauto
    have fixed : EqOn g id (A \ interior (range j)) := fun _ h => outside h.2
    rw [split,image_union,fixed.image_eq_self]
    exact (((isCompact_range ej.continuous).of_isClosed_subset
      (ca.inter closedBox) inter_subset_right).image cg).isClosed.union (ca.sdiff isOpen_interior)
  exact ⟨g,.of_continuous_injective_isClosedMap cg inj closed,inBox,out⟩

end BoundaryPush

variable [T2Space X] {B C : Set X}

abbrev HalfSpace3 := ↥({y : (ℝ × ℝ) × ℝ | 0 ≤ y.2} : Set ((ℝ × ℝ) × ℝ))

/-- A local coordinate system carrying the indicated set to the plane. -/
def BoundaryChartAt (B : Set X) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X HalfSpace3, x ∈ e.source ∧
    ∀ y ∈ e.source, y ∈ B ↔ (e y).val.2 = 0

/-- The only coordinate assumption is the usual half-space chart
at each boundary point, carrying the boundary to the horizontal plane. -/
def HasBoundaryCharts (B : Set X) : Prop :=
  ∀ x ∈ B, BoundaryChartAt B x

section Frontier

omit [T2Space X]

abbrev HalfSpace2 := ↥({p : ℝ × ℝ | 0 ≤ p.2} : Set (ℝ × ℝ))
abbrev Quadrant3 := ↥({p : HalfSpace2 × ℝ | 0 ≤ p.2} : Set (HalfSpace2 × ℝ))

/-- Flattening a corner by splitting at its diagonal. Both faces of
the quadrant become parts of a single horizontal plane. -/
def flattenCorner : Quadrant3 ≃ₜ HalfSpace3 where
  toFun p := ⟨((p.val.1.val.1,p.val.1.val.2 - p.val.2),min p.val.1.val.2 p.val.2),
    le_min (show 0 ≤ p.val.1.val.2 from p.val.1.property) (show 0 ≤ p.val.2 from p.property)⟩
  invFun p := ⟨(⟨(p.val.1.1,p.val.2 + max p.val.1.2 0),
    add_nonneg (show 0 ≤ p.val.2 from p.property) (le_max_right _ _)⟩,p.val.2 + max (-p.val.1.2) 0),
      add_nonneg (show 0 ≤ p.val.2 from p.property) (le_max_right _ _)⟩
  left_inv := by
    rintro ⟨⟨⟨⟨x,y⟩,hy⟩,z⟩,hz⟩
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_)
    · change min y z + max (y-z) 0 = y
      rcases le_total y z with h|h
      · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
      rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
    change min y z + max (-(y-z)) 0 = z
    rw [neg_sub]
    rcases le_total y z with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
    rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]
  right_inv := by
    rintro ⟨⟨⟨x,d⟩,t⟩,ht⟩
    refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) ?_)
    · change t + max d 0 - (t + max (-d) 0) = d
      rcases le_total d 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
      rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    change min (t + max d 0) (t + max (-d) 0) = t
    rcases le_total d 0 with h|h
    · rw [max_eq_right h,add_zero,min_eq_left (le_add_of_nonneg_right (le_max_right _ _))]
    rw [max_eq_right (neg_nonpos.mpr h),add_zero,
      min_eq_right (le_add_of_nonneg_right (le_max_right _ _))]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    fun_prop

theorem flattenCorner_boundary (p : Quadrant3) :
    (flattenCorner p).val.2 = 0 ↔ p.val.1.val.2 = 0 ∨ p.val.2 = 0 := by
  change min p.val.1.val.2 p.val.2 = 0 ↔ _
  constructor
  · rcases le_total p.val.1.val.2 p.val.2 with h|h
    · rw [min_eq_left h]; exact Or.inl
    rw [min_eq_right h]; exact Or.inr
  intro h
  exact le_antisymm (h.elim (fun k => (min_le_left _ _).trans_eq k)
    (fun k => (min_le_right _ _).trans_eq k)) (le_min (show 0 ≤ p.val.1.val.2 from p.val.1.property) (show 0 ≤ p.val.2 from p.property))

variable {Y : Type*} [TopologicalSpace Y] {D : Set Y} {x : X}

/-- Pull a boundary chart back across a local coordinate change. -/
theorem BoundaryChartAt.pullback {e : OpenPartialHomeomorph X Y} (src : x ∈ e.source)
    (base : ∀ p ∈ e.source, p ∈ B ↔ e p ∈ D) (h : BoundaryChartAt D (e x)) :
    BoundaryChartAt B x := by
  obtain ⟨c,hc,eq⟩ := h
  exact ⟨e.trans c,⟨src,hc⟩,fun p hp => (base _ hp.1).trans (eq _ hp.2)⟩

/-- An open embedding on an open set is a chart with the given
coordinate values throughout its source. -/
theorem chart_on_open {U : Set X} (op : IsOpen U) (hx : x ∈ U) {g : ↥U → Y}
    (og : IsOpenEmbedding g) :
    ∃ f : OpenPartialHomeomorph X Y, x ∈ f.source ∧
      ∀ p ∈ f.source, ∃ hu : p ∈ U, f p = g ⟨p,hu⟩ := by
  let : Nonempty ↥U := ⟨⟨x,hx⟩⟩
  let i := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  refine ⟨i.symm.trans (og.toOpenPartialHomeomorph g),
    ⟨i.map_source (show (⟨x,hx⟩ : U) ∈ i.source from mem_univ _),mem_univ _⟩,?_⟩
  intro p hp
  have eq : (i.symm p).val = p := i.right_inv hp.1
  exact ⟨eq ▸ (i.symm p).property,congrArg g (Subtype.ext eq)⟩

/-- Transfer from a homeomorphic subspace model. The boundary condition
is needed only on the open set U. In the tower, this permits discarding
all the closed patches that do not meet x. -/
theorem BoundaryChartAt.of_subspace {A U : Set X} (op : IsOpen U) (u : x ∈ U)
    (sub : U ⊆ A) (e : ↥A ≃ₜ Y) (base : ∀ p : ↥A, p.val ∈ U → (p.val ∈ B ↔ e p ∈ D))
    (h : BoundaryChartAt D (e ⟨x,sub u⟩)) : BoundaryChartAt B x := by
  have openIncl : IsOpenEmbedding (inclusion sub) :=
    .inclusion sub (op.preimage continuous_subtype_val)
  obtain ⟨f,src,act⟩ := chart_on_open op u (e.isOpenEmbedding.comp openIncl)
  refine BoundaryChartAt.pullback (D := D) src ?_ ?_
  · intro p hp
    obtain ⟨hu,eq⟩ := act p hp
    rw [eq]
    exact base ⟨p,sub hu⟩ hu
  rw [(act x src).choose_spec]
  exact h

/-- Restrict a coordinate change to matching subsets. The sets need
not be open. The new source and target are open in their subspaces. -/
theorem restrict_chart {S : Set X} {T : Set Y} {z : ↥S}
    (e : OpenPartialHomeomorph X Y) (hz : z.val ∈ e.source)
    (cut : ∀ p ∈ e.source, p ∈ S ↔ e p ∈ T) :
    ∃ f : OpenPartialHomeomorph ↥S ↥T, z ∈ f.source ∧
      ∀ p ∈ f.source, p.val ∈ e.source ∧ (f p).val = e p.val := by
  classical
  let t : ↥T := ⟨e z.val,(cut _ hz).mp z.property⟩
  let u : ↥S → ↥T := fun p => if h : e p.val ∈ T then ⟨e p.val,h⟩ else t
  let v : ↥T → ↥S := fun q => if h : e.symm q.val ∈ S then ⟨e.symm q.val,h⟩ else z
  have ueq (p : ↥S) (h : p.val ∈ e.source) : (u p).val = e p.val := by
    simp only [u,dif_pos ((cut p.val h).mp p.property)]
  have veq (q : ↥T) (h : q.val ∈ e.target) : (v q).val = e.symm q.val := by
    have m : e.symm q.val ∈ S := (cut _ (e.map_target h)).mpr (by rw [e.right_inv h]; exact q.property)
    simp only [v,dif_pos m]
  have us : MapsTo u ((Subtype.val : S → X) ⁻¹' e.source) ((Subtype.val : T → Y) ⁻¹' e.target) := by
    intro p hp
    change (u p).val ∈ e.target
    rw [ueq _ hp]
    exact e.map_source hp
  have vt : MapsTo v ((Subtype.val : T → Y) ⁻¹' e.target) ((Subtype.val : S → X) ⁻¹' e.source) := by
    intro q hq
    change (v q).val ∈ e.source
    rw [veq _ hq]
    exact e.map_target hq
  let f : OpenPartialHomeomorph ↥S ↥T := {
    toFun := u
    invFun := v
    source := (Subtype.val : S → X) ⁻¹' e.source
    target := (Subtype.val : T → Y) ⁻¹' e.target
    map_source' := us
    map_target' := vt
    left_inv' := by
      intro p h
      apply Subtype.ext
      rw [veq _ (us h),ueq _ h,e.left_inv h]
    right_inv' := by
      intro q h
      apply Subtype.ext
      rw [ueq _ (vt h),veq _ h,e.right_inv h]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
        (fun p h => ueq p h)
    continuousOn_invFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
        (fun q h => veq q h) }
  exact ⟨f,hz,fun p h => ⟨h,ueq p h⟩⟩

/-- The zero section has a plane chart off the original boundary D,
or a half-plane chart carrying D to its edge. -/
def SectionChart (D : Set Y) (y : Y) : Prop :=
  (∃ c : OpenPartialHomeomorph Y (ℝ × ℝ), y ∈ c.source ∧ Disjoint c.source D) ∨
  (∃ c : OpenPartialHomeomorph Y HalfSpace2, y ∈ c.source ∧
    ∀ p ∈ c.source, p ∈ D ↔ (c p).val.2 = 0)

/-- A product chart whose vertical coordinate cuts out the region S
gives a half-space chart there. The new boundary is the union of the
old boundary and the zero level, including their intersection. -/
theorem BoundaryChartAt.of_product {S : Set X} {F : Set ↥S} {z : ↥S}
    (e : OpenPartialHomeomorph X (Y × ℝ)) (hz : z.val ∈ e.source)
    (cut : ∀ p ∈ e.source, p ∈ S ↔ 0 ≤ (e p).2)
    (base : ∀ p : ↥S, p.val ∈ e.source → (p ∈ F ↔ (e p.val).1 ∈ D ∨ (e p.val).2 = 0))
    (h : SectionChart D (e z.val).1) : BoundaryChartAt F z := by
  rcases h with ⟨c,hc,disj⟩|⟨c,hc,old⟩
  · let g := e.trans (c.prod (OpenPartialHomeomorph.refl ℝ))
    have mem : z.val ∈ g.source := ⟨hz,hc,mem_univ _⟩
    obtain ⟨f,hf,fval⟩ := restrict_chart (z := z) (T := {p : (ℝ × ℝ) × ℝ | 0 ≤ p.2})
      g mem (fun p hp => cut p hp.1)
    refine ⟨f,hf,?_⟩
    intro p hp
    obtain ⟨m,v⟩ := fval p hp
    rw [base p m.1,v]
    exact or_iff_right (disjoint_left.mp disj m.2.1)
  let g := e.trans (c.prod (OpenPartialHomeomorph.refl ℝ))
  have mem : z.val ∈ g.source := ⟨hz,hc,mem_univ _⟩
  obtain ⟨f,hf,fval⟩ := restrict_chart (z := z) (T := {p : HalfSpace2 × ℝ | 0 ≤ p.2})
    g mem (fun p hp => cut p hp.1)
  refine ⟨f.trans flattenCorner.toOpenPartialHomeomorph,⟨hf,mem_univ _⟩,?_⟩
  intro p hp
  obtain ⟨m,v⟩ := fval p hp.1
  change p ∈ F ↔ (flattenCorner (f p)).val.2 = 0
  rw [base p m.1,old (e p.val).1 m.2.1,flattenCorner_boundary,v]
  rfl

end Frontier
end
end WeakSakuma
end
end

/-! ## Relative -/
section

/-!
# The boundary at every level of the tower

On a level projecting by q to the starting space, a point is interior
if its image is interior and q is a local homeomorphism there. This is
an open condition. It descends through every step, even where the lifted
image is a proper subset of the covering space.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial Terminal
noncomputable section

section Regularity
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def regularPart (q : X → Y) (O : Set Y) : Set X :=
  {x | q x ∈ O ∧ ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ q = e}

theorem regularPart_open {q : X → Y} (cq : Continuous q) {O : Set Y} (hO : IsOpen O) :
    IsOpen (regularPart q O) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨h,e,he,eq⟩
  exact ⟨q ⁻¹' O ∩ e.source,fun y hy => ⟨hy.1,e,hy.2,eq⟩,
    (hO.preimage cq).inter e.open_source,h,he⟩

theorem regularPart_down {q : X → Y} {p : Z → X} (cq : Continuous q)
    (iq : IsLocallyInjective q) (cp : Continuous p) (O : Set Y) :
    MapsTo p (regularPart (q ∘ p) O) (regularPart q O) := by
  rintro z ⟨ho,e,hz,eq⟩
  refine ⟨ho,?_⟩
  let s : e.target → X := fun y => p (e.symm y.val)
  have cs : Continuous s := cp.comp (continuousOn_iff_continuous_restrict.mp e.continuousOn_invFun)
  have sec (y : e.target) : q (s y) = y.val := by
    change (q ∘ p) (e.symm y.val) = _
    rw [eq,e.right_inv y.property]
  let y : e.target := ⟨e z,e.map_source hz⟩
  have atZ : s y = p z := congrArg p (e.left_inv hz)
  rw [← atZ]
  exact chart_at_section cq iq cs sec y (by rw [e.open_target.interior_eq]; exact y.property)

end Regularity

def Spans {X : Type} [TopologicalSpace X] (a : T → X) (U : Set X) : Prop :=
  ∃ d : StandardDisk → X, IsClosedEmbedding d ∧ (∀ s, d (diskBoundary s) = a s) ∧
    ∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U

end
end WeakSakuma
end
end

/-! ## Exterior -/
section

/-!
# Lifting the winding-one disk through a compact exterior

The bound R is chosen after the continuous disk. The conclusion applies
to every presentation of the compact exterior by a finite three-dimensional
complex. No triangulation of the original continuous disk is required.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial Metric
noncomputable section

def exterior (F : Domain → R3) (R : ℝ) :=
  closedBall (0 : R3) R \ F '' OpenTube

def inside (F : Domain → R3) (R : ℝ) :=
  ball (0 : R3) R \ F '' Tube

variable {F : Domain → R3} {R : ℝ} {m : ℤ} {f : StandardDisk → R3}

theorem inside_open (cf : Continuous F) (R : ℝ) : IsOpen (inside F R) :=
  isOpen_ball.sdiff (compact_tube.image cf).isClosed

theorem slope_in (F : Domain → R3) (m : ℤ) (t : T) : slope F m t ∈ F '' Tube :=
  ⟨(t,rim (m • t)),by simp [Tube],rfl⟩

theorem slope_out (hi : InjOn F DoubleTube) (m : ℤ) (t : T) :
    slope F m t ∉ F '' OpenTube := by
  rintro ⟨x,hx,e⟩
  have h : ‖x.2‖ < 1 := hx
  have eq : x = (t,rim (m • t)) := unit_inj F hi h.le (by simp [Tube]) e
  rw [eq,rim_norm] at h
  exact lt_irrefl _ h

theorem ProperMap.in_exterior (h : ProperMap F m f) (hi : InjOn F DoubleTube)
    (bound : range f ⊆ ball (0 : R3) R) : range f ⊆ exterior F R := by
  rintro _ ⟨z,rfl⟩
  refine ⟨ball_subset_closedBall (bound (mem_range_self z)),?_⟩
  rcases disk_cases z with ⟨s,rfl⟩|hz
  · rw [h.boundary]
    exact slope_out hi m s
  rintro ⟨x,hx,e⟩
  exact h.proper z hz ⟨x,le_of_lt (show ‖x.2‖ < 1 from hx),e⟩

theorem ProperMap.inside_iff (h : ProperMap F m f) (bound : range f ⊆ ball (0 : R3) R)
    (z : StandardDisk) : f z ∈ inside F R ↔ ‖z.val‖ < 1 := by
  refine ⟨fun hz => ?_,fun hz => ⟨bound (mem_range_self _),h.proper z hz⟩⟩
  rcases disk_cases z with ⟨s,rfl⟩|hlt
  · exact False.elim (hz.2 (by rw [h.boundary]; exact slope_in F m s))
  exact hlt

/-- A realization of the compact exterior. The dimension bound is
expressed by the number of nonzero barycentric coordinates. -/
structure Presentation (F : Domain → R3) (R : ℝ) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4
  e : ↥K.points → R3
  emb : IsEmbedding e
  image : range e = exterior F R

attribute [instance] Presentation.finite

namespace Presentation

variable (P : Presentation F R)

def openPart := P.e ⁻¹' inside F R

theorem op (cf : Continuous F) : IsOpen P.openPart :=
  (inside_open cf _).preimage P.emb.continuous

theorem coordinates (cf : Continuous f) (sub : range f ⊆ exterior F R) :
    ∃ g : StandardDisk → ↥P.K.points, Continuous g ∧ ∀ z, P.e (g z) = f z := by
  rw [← P.image] at sub
  choose g hg using fun z => sub (mem_range_self (f := f) z)
  exact ⟨g,P.emb.continuous_iff.mpr ((show P.e ∘ g = f from funext hg).symm ▸ cf),hg⟩

structure Rise (f : StandardDisk → R3) where
  g : StandardDisk → ↥P.K.points
  cg : Continuous g
  down : ∀ z, P.e (g z) = f z
  n : ℕ
  L : StarGraph P.K g (1/8) n
  B : Stage ↥L.block
  last : L.Last B
  r : Projection L.stage B

namespace Rise
variable {P} (H : P.Rise f)

def disk := H.B.f ∘ H.L.graph
def curve := H.disk ∘ diskBoundary
def interiorSet := regularPart H.r.q P.openPart

theorem down_disk (z : StandardDisk) : P.e (H.r.q (H.disk z)) = f z := by
  change P.e (H.r.q (H.B.f (H.L.graph z))) = _
  rw [H.r.proj]
  exact H.down z

theorem locally : IsLocalHomeomorphOn H.r.q (range H.disk) :=
  H.L.graph_charts H.last.full H.last.tracks H.r

theorem interior_open (cf : Continuous F) : IsOpen H.interiorSet :=
  regularPart_open H.r.cont (P.op cf)

theorem proper (h : ProperMap F m f) (bound : range f ⊆ ball (0 : R3) R)
    (z : StandardDisk) : H.disk z ∈ H.interiorSet ↔ ‖z.val‖ < 1 := by
  have eq : H.r.q (H.disk z) ∈ P.openPart ↔ ‖z.val‖ < 1 := by
    change P.e (H.r.q (H.disk z)) ∈ inside F R ↔ _
    rw [H.down_disk,h.inside_iff bound]
  exact ⟨fun hx => eq.mp hx.1,fun hz => ⟨eq.mpr hz,H.locally _ (mem_range_self _)⟩⟩

theorem embedded (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m)) :
    IsClosedEmbedding H.curve := by
  have cb : Continuous diskBoundary :=
    diskPoint_spans.1.comp (continuous_id.prodMk continuous_const)
  apply ((H.B.cf.comp (H.L.graph_cont H.cg)).comp cb).isClosedEmbedding
  intro s t eq
  apply em.injective
  rw [← h.boundary,← h.boundary,← H.down_disk,← H.down_disk]
  exact congrArg (P.e ∘ H.r.q) eq

end Rise
end Presentation

end
end WeakSakuma
end
end

/-! ## Collisions -/
section

/-!
# Projecting a disk through an actual two-sheeted cover

The ordered double locus is compact, even though it is defined off
the diagonal. Its involution is free and its two coordinate projections
are embeddings. All identifications lie a uniform distance inside the rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X]

def collisions (f : StandardDisk → X) : Set (StandardDisk × StandardDisk) :=
  {p | p.1 ≠ p.2 ∧ f p.1 = f p.2}

variable {p : ConnectedCover X} {d : StandardDisk → p.E}

omit [T2Space X] in
theorem other_lift (two : p.Two) (x : p.E) :
    ∃! y, x ≠ y ∧ p.q x = p.q y := by
  obtain ⟨a,b,ne,ea,eb,h⟩ := two (p.q x)
  rcases h x rfl with rfl|rfl
  · refine ⟨b,⟨ne,eb.symm⟩,fun z e => ?_⟩
    exact (h z e.2.symm).resolve_left (Ne.symm e.1)
  refine ⟨a,⟨ne.symm,ea.symm⟩,fun z e => ?_⟩
  exact (h z e.2.symm).resolve_right (Ne.symm e.1)

omit [T2Space X] in
theorem collisions_closed (two : p.Two) (hd : IsEmbedding d) :
    IsClosed (collisions (p.q ∘ d)) := by
  obtain ⟨τ,_,free,proj⟩ := double_deck p.cov (other_lift two)
  have eq : collisions (p.q ∘ d) =
      {v : StandardDisk × StandardDisk | τ (d v.1) = d v.2} := by
    ext v
    change (v.1 ≠ v.2 ∧ p.q (d v.1) = p.q (d v.2)) ↔ _
    rw [proj]
    exact ⟨fun h => h.2.resolve_left (fun e => h.1 (hd.injective e)),fun e =>
      ⟨fun bad => free _ (e.trans (congrArg d bad.symm)),Or.inr e⟩⟩
  rw [eq]
  exact isClosed_eq (τ.continuous.comp (hd.continuous.comp continuous_fst))
    (hd.continuous.comp continuous_snd)

omit [T2Space X] in
theorem protected_projection (two : p.Two) (hd : IsEmbedding d) {a : T → X} {U : Set X}
    (ia : Injective a) (outside : ∀ s, a s ∉ U)
    (edge : ∀ s, p.q (d (diskBoundary s)) = a s)
    (inside : ∀ z : StandardDisk, ‖z.val‖ < 1 → p.q (d z) ∈ U) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ z w : StandardDisk, r < ‖z.val‖ → p.q (d z) = p.q (d w) → z = w := by
  let S := collisions (p.q ∘ d)
  have lt (u : StandardDisk × StandardDisk) (hu : u ∈ S) : ‖u.1.val‖ < 1 := by
    rcases disk_cases u.1 with ⟨s,hs⟩|h
    · exfalso
      have eq : a s = p.q (d u.2) := (edge s).symm.trans
        ((congrArg (p.q ∘ d) hs).trans hu.2)
      rcases disk_cases u.2 with ⟨t,ht⟩|h
      · have st : s = t := ia (eq.trans ((congrArg (p.q ∘ d) ht.symm).trans (edge t)))
        exact hu.1 (hs.symm.trans ((congrArg diskBoundary st).trans ht))
      exact outside s (eq.symm ▸ inside _ h)
    exact h
  by_cases he : S.Nonempty
  · obtain ⟨u,hu,hm⟩ := (collisions_closed two hd).isCompact.exists_isMaxOn he
      (f := fun v => ‖v.1.val‖) continuous_fst.subtype_val.norm.continuousOn
    refine ⟨_,norm_nonneg _,lt u hu,fun z w hz e => ?_⟩
    by_contra bad
    exact hz.not_ge (hm (show (z,w) ∈ S from ⟨bad,e⟩))
  exact ⟨0,le_rfl,zero_lt_one,fun z w _ e => by
    by_contra bad
    exact he ⟨(z,w),bad,e⟩⟩

end
end WeakSakuma
end
end

/-! ## LocalCrossing -/
section


/-!
# Assembling one product chart per embedded double curve

The local input is available on an arbitrary neighborhood of a single
embedded projected curve with its two preimages. We select the pairs,
separate their images by compactness, choose one chart for each pair,
and recover both coordinate systems and the disjoint source annuli.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section

/-- A source annulus about a prescribed curve, together with a
Schoenflies filling at its inner rim. The center is specified as a set. -/
structure OneBand (γ : T → StandardDisk) where
  band : T × I → StandardDisk
  emb : IsEmbedding band
  center : range (fun s => band (s,halfLevel)) = range γ
  cap : StandardDisk → StandardDisk
  disk : IsEmbedding cap
  seam : range (fun s => band (s,1)) = range (cap ∘ diskBoundary)
  clean : ∀ z, ‖z.val‖ < 1 → cap z ∉ range band
  open_inside : IsOpen ((range band ∪ range cap) \ range (fun s => band (s,0)))
  inner : ∀ s, diskBoundary s ∉ range band ∪ range cap

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem finite_disjoint_neighborhoods {K : Type} [Finite K] (S : K → Set X)
    (co : ∀ k, IsCompact (S k)) (dis : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ W : K → Set X, (∀ k, IsOpen (W k)) ∧ (∀ k, S k ⊆ W k) ∧
      ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
  have aux (i j) : ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ S i ⊆ u ∧ S j ⊆ v ∧
      (i ≠ j → Disjoint u v) := by
    by_cases e : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun h => (h e).elim⟩
    obtain ⟨u,v,a,b,c,d,h⟩ := SeparatedNhds.of_isCompact_isCompact (co i) (co j) (dis i j e)
    exact ⟨u,v,a,b,c,d,fun _ => h⟩
  choose u v h using aux
  refine ⟨fun k => ⋂ j, u k j ∩ v j k,?_,?_,?_⟩
  · exact fun k => isOpen_iInter_of_finite fun j => (h k j).1.inter (h j k).2.1
  · exact fun k _ m => mem_iInter.mpr fun j => ⟨(h k j).2.2.1 m,(h j k).2.2.2.1 m⟩
  exact fun i j e => disjoint_left.mpr fun _ a b => disjoint_left.mp ((h i j).2.2.2.2 e)
    (mem_iInter.mp a j).1 (mem_iInter.mp b i).2

/-- A single crossing chart for the two sides of one curve. The
horizontal and vertical coordinates are the old sheets. -/
structure LocalCrossing (f : StandardDisk → X) (U : Set X) (γ η : T → StandardDisk) where
  left : OneBand γ
  right : OneBand η
  chart : T × I × I → X
  emb : IsEmbedding chart
  horizontal : ∀ s u, chart (s,u,halfLevel) = f (left.band (s,u))
  vertical : ∀ s v, chart (s,halfLevel,v) = f (right.band (s,v))
  axes : ∀ s u v, 0 < u → u < 1 → 0 < v → v < 1 →
    chart (s,u,v) ∈ range f → u = halfLevel ∨ v = halfLevel
  safe : range chart ⊆ U

namespace LocalCrossing
variable {f : StandardDisk → X} {U : Set X} {γ η : T → StandardDisk}
    (G : LocalCrossing f U γ η)

section
omit [T2Space X]

theorem disjoint (h : Disjoint (range γ) (range η)) :
    Disjoint (range G.left.band) (range G.right.band) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨s,u⟩,rfl⟩ ⟨⟨t,v⟩,e⟩
  have eq := G.emb.injective ((G.vertical t v).trans
    ((congrArg f e).trans (G.horizontal s u).symm))
  have a : u = halfLevel := congrArg Prod.fst (congrArg Prod.snd eq.symm)
  have b : v = halfLevel := congrArg Prod.snd (congrArg Prod.snd eq)
  subst u v
  rw [← G.left.center,← G.right.center] at h
  exact disjoint_left.mp h (mem_range_self s) ⟨t,e⟩

def side : Bool → T → StandardDisk
  | false => γ
  | true => η

def ann : (b : Bool) → OneBand (side (γ := γ) (η := η) b)
  | false => G.left
  | true => G.right

def box : Bool → T × I × I → X
  | false => G.chart
  | true => G.chart ∘ (Homeomorph.refl T).prodCongr (Homeomorph.prodComm I I)

theorem box_emb (b : Bool) : IsEmbedding (G.box b) := by
  cases b
  · exact G.emb
  exact G.emb.comp ((Homeomorph.refl T).prodCongr (Homeomorph.prodComm I I)).isEmbedding

theorem sub (b : Bool) : range (G.box b) ⊆ range G.chart := by
  rintro _ ⟨x,rfl⟩
  cases b <;> exact ⟨_,rfl⟩

theorem axis (b : Bool) (s : T) (t : I) :
    G.box b (s,t,halfLevel) = f ((G.ann b).band (s,t)) := by
  cases b
  · exact G.horizontal _ _
  exact G.vertical _ _

theorem band_sub (b : Bool) {x : StandardDisk} (h : x ∈ range (G.ann b).band) :
    f x ∈ range G.chart := by
  obtain ⟨⟨s,t⟩,rfl⟩ := h
  exact G.sub b ⟨_,G.axis b s t⟩

theorem axis_test (b : Bool) (s : T) (u v : I) (lo : 0 < u) (hi : u < 1)
    (p : 0 < v) (q : v < 1) (m : G.box b (s,u,v) ∈ range f) :
    u = halfLevel ∨ v = halfLevel := by
  cases b
  · exact G.axes s u v lo hi p q m
  exact (G.axes s v u p q lo hi m).symm

/-- The two labels use the very same parameters in one chart. -/
theorem flip (b : Bool) (s : T) (u v : I) :
    G.box b (s,u,v) = G.box (!b) (s,v,u) := by cases b <;> rfl

end

section
variable {K : Type} [Fintype K] {a b : K → T → StandardDisk}
    (g : ∀ i, LocalCrossing f U (a i) (b i))
    (dis : ∀ i, Disjoint (range (a i)) (range (b i)))
    (apart : ∀ i j, i ≠ j → Disjoint (range (g i).chart) (range (g j).chart))

def annuli : Annuli (K × Bool) where
  band k := ((g k.1).ann k.2).band
  emb k := ((g k.1).ann k.2).emb
  separate := by
    rintro ⟨i,r⟩ ⟨j,s⟩ ne
    by_cases e : i = j
    · subst j
      cases r <;> cases s
      · exact (ne rfl).elim
      · exact (g i).disjoint (dis i)
      · exact ((g i).disjoint (dis i)).symm
      exact (ne rfl).elim
    exact disjoint_left.mpr fun _ x y => disjoint_left.mp (apart _ _ e)
      ((g i).band_sub r x) ((g j).band_sub s y)
  cap k := ((g k.1).ann k.2).cap
  disk k := ((g k.1).ann k.2).disk
  seam k := ((g k.1).ann k.2).seam
  clean k := ((g k.1).ann k.2).clean
  open_inside k := ((g k.1).ann k.2).open_inside
  inner k := ((g k.1).ann k.2).inner

end
end LocalCrossing

end
end WeakSakuma
end
end

/-! ## LocalProjection -/
section


/-!
# Euclidean coordinates on the open part of every tower level

The chart map is the actual composite projection into three-space.
Consequently any two such charts on the same level agree wherever
both are defined. The same statement holds in a connected cover.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial Metric Function
noncomputable section

variable {F : Domain → R3} {R : ℝ}

theorem tube_closure : closure OpenTube = Tube := by
  have h : OpenTube = (univ : Set T) ×ˢ ball (0 : ℝ × ℝ) 1 := by
    ext x
    simp [OpenTube,mem_ball]
  rw [h,closure_prod_eq,closure_univ,closure_ball _ one_ne_zero]
  ext x
  simp [Tube,mem_closedBall]

/-- The chosen open part is exactly the ambient interior, including
when the exterior has no points. -/
theorem interior_exterior (cf : Continuous F) (R : ℝ) :
    interior (exterior F R) = inside F R := by
  have ht : closure (F '' OpenTube) = F '' Tube := by
    refine Set.Subset.antisymm (closure_minimal (image_mono ?_) (compact_tube.image cf).isClosed) ?_
    · exact fun p h => (show ‖p.2‖ < 1 from h).le
    rw [← tube_closure]
    exact image_closure_subset_closure_image cf
  change interior (closedBall (0:R3) R ∩ (F '' OpenTube)ᶜ) = _
  rw [interior_inter,interior_closedBall',interior_compl,ht]
  rfl

namespace Presentation

variable (P : Presentation F R) {X : Type} [TopologicalSpace X]

theorem euclidean (cf : Continuous F) : IsLocalHomeomorphOn P.e P.openPart := by
  intro x hx
  let e := P.emb.toHomeomorph
  have mem : (e x).val ∈ interior (range P.e) := by
    change P.e x ∈ interior (range P.e)
    rw [P.image,interior_exterior cf]
    exact hx
  have sec (y) : P.e (e.symm y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  have loc : IsLocallyInjective P.e :=
    fun _ => ⟨univ,isOpen_univ,mem_univ _,P.emb.injective.injOn⟩
  have h := chart_at_section P.emb.continuous loc e.symm.continuous sec (e x) mem
  rw [e.symm_apply_apply] at h
  exact h

/-- Uniform coordinates downstairs, with precisely the domain where
the projection can be used as a chart. -/
theorem local_projection (cf : Continuous F) (q : X → ↥P.K.points) :
    IsLocalHomeomorphOn (P.e ∘ q) (regularPart q P.openPart) :=
  (P.euclidean cf).comp (fun _ h => h.2) (fun _ h => h.1)

end Presentation
end
end WeakSakuma
end
end

/-! ## RelativeLift -/
section


/-!
# Relative lifting of small perturbations

On a compact part of the source where the projection is a local
homeomorphism, the product of the projection with the identity has
an inverse on a neighborhood of the graph. This lets us lift a nearby
perturbation without choosing separate inverses on overlapping charts.
-/
@[expose] public section
namespace WeakSakuma.Perturb
open Set Topology Function
noncomputable section

variable {X E Y : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {K : Set X} {U : Set E} {p : E → Y}

theorem graph_chart (loc : IsLocalHomeomorphOn p U) (op : IsOpen U)
    (f : C(X,E)) (hk : IsCompact K) (ne : K.Nonempty) (inside : MapsTo f K U) :
    ∃ c : OpenPartialHomeomorph (X × Y) (X × E),
      (∀ x ∈ K, (x,p (f x)) ∈ c.source ∧ c (x,p (f x)) = (x,f x)) ∧
      ∀ z ∈ c.source, (c z).2 ∈ U ∧ p (c z).2 = z.2 := by
  let g : X → X × E := fun x => (x,f x)
  let q : X × E → X × Y := Prod.map id p
  have cl : IsLocalHomeomorphOn q (Prod.snd ⁻¹' U) := by
    intro z hz
    obtain ⟨c,src,eq⟩ := loc z.2 hz
    exact ⟨(OpenPartialHomeomorph.refl X).prod c,⟨mem_univ _,src⟩,
      congrArg (Prod.map (id : X → X)) eq⟩
  have dom : g '' K ⊆ Prod.snd ⁻¹' U := image_subset_iff.mpr inside
  have inj : InjOn q (g '' K) := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ h
    exact congrArg g (show x = y from congrArg Prod.fst h)
  have sk := hk.image (show Continuous g from continuous_id.prodMk f.continuous)
  obtain ⟨V,ov,hV,iV⟩ := inj.exists_isOpen_superset sk
    (fun _ h => cl.continuousAt (dom h)) (by
      intro z hz
      obtain ⟨c,hc,eq⟩ := cl _ (dom hz)
      exact ⟨c.source,c.open_source.mem_nhds hc,eq.symm ▸ c.injOn⟩)
  let S := V ∩ Prod.snd ⁻¹' U
  have os : IsOpen S := ov.inter (op.preimage continuous_snd)
  have sub : g '' K ⊆ S := subset_inter hV dom
  letI : Nonempty ↥S := (ne.image g |>.mono sub).to_subtype
  have localS : IsLocalHomeomorph (S.restrict q) := by
    intro x
    obtain ⟨a,ha,ea⟩ := os.isOpenEmbedding_subtypeVal.isLocalHomeomorph x
    obtain ⟨b,hb,eb⟩ := cl x.val x.property.2
    refine ⟨a.trans b,⟨ha,?_⟩,?_⟩
    · change a x ∈ b.source
      rw [← ea]; exact hb
    change q ∘ (Subtype.val : S → _) = b ∘ a
    exact congrArg₂ Function.comp eb ea
  have emb : IsOpenEmbedding (S.restrict q) :=
    localS.isOpenEmbedding_of_injective fun x y h => Subtype.ext (iV x.property.1 y.property.1 h)
  let a := emb.toOpenPartialHomeomorph _
  let b := os.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : S → X × E)
  refine ⟨a.symm.trans b,?_,?_⟩
  · intro x hx
    let z : ↥S := ⟨g x,sub (mem_image_of_mem g hx)⟩
    have hz : z ∈ a.source := mem_univ _
    exact ⟨⟨a.map_source hz,mem_univ _⟩,congrArg b (a.left_inv hz)⟩
  intro z hz
  exact ⟨(a.symm z).property.2,congrArg Prod.snd (a.right_inv hz.1)⟩

variable [CompactSpace X]

/-- Lift any sufficiently close perturbation supported in K. Even
when K has empty interior, continuity along its frontier is automatic.
The lifted perturbation may be required to lie in any prescribed open
neighborhood for the compact-open topology. -/
theorem relative_lift (cp : Continuous p) (loc : IsLocalHomeomorphOn p U) (op : IsOpen U)
    (f : C(X,E)) (hk : IsCompact K) (inside : MapsTo f K U)
    {W : Set C(X,E)} (ow : IsOpen W) (hw : f ∈ W) :
    ∃ N : Set C(X,Y), IsOpen N ∧ (⟨p ∘ f,cp.comp f.continuous⟩ : C(X,Y)) ∈ N ∧
      ∀ g ∈ N, EqOn g (p ∘ f) Kᶜ → ∃ u ∈ W, p ∘ u = g ∧ EqOn u f Kᶜ ∧ MapsTo u K U := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ne
  · refine ⟨univ,isOpen_univ,mem_univ _,fun g _ eq => ⟨f,hw,?_,(fun _ _ => rfl),inside⟩⟩
    exact funext fun x => (eq (show x ∈ (∅ : Set X)ᶜ from by simp)).symm
  obtain ⟨c,branch,inv⟩ := graph_chart loc op f hk ne inside
  let g₀ : C(X,Y) := ⟨p ∘ f,cp.comp f.continuous⟩
  let v : C(X,Y) × X → X × Y := fun z => (z.2,z.1 z.2)
  have cv : Continuous v := continuous_snd.prodMk (continuous_fst.eval continuous_snd)
  have sub : {g₀} ×ˢ K ⊆ v ⁻¹' c.source := by
    rintro ⟨g,x⟩ ⟨h,hx⟩
    obtain rfl : g = g₀ := h
    exact (branch x hx).1
  obtain ⟨V,T,oV,_,v₀,kt,safe⟩ :=
    generalized_tube_lemma isCompact_singleton hk (c.open_source.preimage cv) sub
  let A := {g : C(X,Y) | g ∈ V ∧ EqOn g (p ∘ f) Kᶜ}
  let a₀ : ↥A := ⟨g₀,v₀ rfl,fun _ _ => rfl⟩
  let b : ↥A × X → X × Y := fun z => (z.2,z.1.val z.2)
  have cb : Continuous b := continuous_snd.prodMk (continuous_fst.subtype_val.eval continuous_snd)
  have ok (a : ↥A) (x : X) (h : x ∈ K) : b (a,x) ∈ c.source :=
    safe (show (a.val,x) ∈ V ×ˢ T from ⟨a.property.1,kt h⟩)
  let u (z : ↥A × X) := if z.2 ∈ K then (c (b z)).2 else f z.2
  have equal (a : ↥A) (x : X) (eq : a.val x = p (f x)) : u (a,x) = f x := by
    by_cases m : x ∈ K
    · change (if x ∈ K then (c (x,a.val x)).2 else f x) = _
      rw [if_pos m,eq,(branch x m).2]
    simp [u,m]
  have cu : Continuous u := by
    let M := (Prod.snd : ↥A × X → X) ⁻¹' K
    have closed : IsClosed M := hk.isClosed.preimage continuous_snd
    have pull : ContinuousOn u M := by
      have maps : MapsTo b M c.source := fun z h => ok z.1 z.2 h
      exact (c.continuousOn.comp cb.continuousOn maps).snd.congr
        (fun z hz => if_pos (show z.2 ∈ K from hz))
    have fix : ContinuousOn u (closure Mᶜ) := by
      apply (f.continuous.comp continuous_snd).continuousOn.congr
      intro z hz
      have cl : z.2 ∈ closure Kᶜ := by
        have t : closure Mᶜ ⊆ (Prod.snd : ↥A × X → X) ⁻¹' closure Kᶜ :=
          closure_minimal (fun _ h => subset_closure h) (isClosed_closure.preimage continuous_snd)
        exact t hz
      exact equal z.1 z.2 (z.1.property.2.closure z.1.val.continuous
        (cp.comp f.continuous) cl)
    apply continuousOn_univ.mp
    apply (pull.union_of_isClosed fix closed isClosed_closure).mono
    intro z _
    exact (em (z ∈ M)).imp_right (fun h => subset_closure h)
  let J : C(↥A,C(X,E)) := (⟨u,cu⟩ : C(↥A × X,E)).curry
  have original : J a₀ = f := ContinuousMap.ext fun x => equal a₀ x rfl
  obtain ⟨N,oN,jN⟩ := isOpen_induced_iff.mp (ow.preimage J.continuous)
  have n₀ : a₀.val ∈ N := by
    change a₀ ∈ Subtype.val ⁻¹' N
    rw [jN,mem_preimage,original]
    exact hw
  refine ⟨V ∩ N,oV.inter oN,⟨a₀.property.1,n₀⟩,?_⟩
  intro g hg eq
  let a : ↥A := ⟨g,hg.1,eq⟩
  have ja : J a ∈ W := by
    change a ∈ J ⁻¹' W
    rw [← jN]
    exact hg.2
  have val (x : X) (m : x ∈ K) : J a x = (c (b (a,x))).2 := if_pos m
  refine ⟨J a,ja,?_,fun x hx => equal a x (eq hx),?_⟩
  · funext x
    change p (J a x) = g x
    by_cases m : x ∈ K
    · rw [val x m]
      exact (inv _ (ok a x m)).2
    rw [show J a x = f x from equal a x (eq m)]
    exact (eq m).symm
  intro x hx
  rw [val x hx]
  exact (inv _ (ok a x hx)).1

end
end WeakSakuma.Perturb
end
end

/-! ## ProjectedGerm -/
section

/-!
# Lifting two transverse strips

Only local injectivity along the central circle is tested in Euclidean
coordinates. The product in three-space can intersect itself away from
each of those local tests, even along the central circle. Upstairs the
compact center is simple, so the lifted chart embeds after shrinking.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
  {γ η : T → StandardDisk} {U : Set X}

structure ProjectedGerm (q : X → R3) (f : StandardDisk → X) (γ η : T → StandardDisk) where
  A : T × I → StandardDisk
  B : T × I → StandardDisk
  ca : Continuous A
  cb : Continuous B
  start : ∀ s, A (s,halfLevel) = γ s
  other : ∀ s, B (s,halfLevel) = η s
  k : T × I × I → R3
  ck : Continuous k
  hor : ∀ s u, k (s,u,halfLevel) = q (f (A (s,u)))
  vert : ∀ s v, k (s,halfLevel,v) = q (f (B (s,v)))
  loc : ∀ s, ∃ V ∈ 𝓝 (s,halfLevel,halfLevel), InjOn k V

end
end WeakSakuma
end
end

/-! ## StripRange -/
section


/-!
# Keeping track of the support of the resolved disk

The final disk lies on the retained parts of the old disk and the new
joining strips. This lets later arguments control its image without
putting any regularity condition on the reparametrizations used in gluing.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Crossing
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X}
    {U S : Set X} {C : T → X}

/-- Each pair comes with one common chart. Use its two transverse
strips directly, attaching each outer rim to the opposite inner cap. -/
theorem LocalCrossing.resolve_in {K : Type} [Fintype K] {a b : K → T → StandardDisk}
    (g : ∀ i, LocalCrossing f U (a i) (b i))
    (dis : ∀ i, Disjoint (range (a i)) (range (b i)))
    (apart : ∀ i j, i ≠ j → Disjoint (range (g i).chart) (range (g j).chart))
    (locus : ∀ z, (∃ w, z ≠ w ∧ f z = f w) ↔ ∃ i, z ∈ range (a i) ∪ range (b i))
    (cf : Continuous f) (bd : ∀ s, f (diskBoundary s) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → f z ∈ U)
    (old : range f ⊆ S) (inS : ∀ i r, range ((g i).box r ∘ north) ⊆ S) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧
      (∀ s, d (diskBoundary s) = C s) ∧
      (∀ z : StandardDisk, ‖z.val‖ < 1 → d z ∈ U) ∧ range d ⊆ S := by
  let A := annuli g dis apart
  let strip (k : K × Bool) := (g k.1).box k.2 ∘ north
  let mate (k : K × Bool) := (k.1,!k.2)
  have invol : Involutive mate := by intro k; simp [mate]
  have sub (k : K × Bool) : range (strip k) ⊆ range (g k.1).chart :=
    (range_comp_subset_range _ _).trans ((g k.1).sub k.2)
  have sep (k l : K × Bool) (ne : k ≠ l) : Disjoint (range (strip k)) (range (strip l)) := by
    by_cases e : k.1 = l.1
    · obtain ⟨i,r⟩ := k
      obtain ⟨j,s⟩ := l
      change i = j at e
      subst j
      have d : Disjoint (range ((g i).chart ∘ north)) (range ((g i).chart ∘ east)) := by
        rw [range_comp,range_comp]
        exact disjoint_image_of_injective (g i).emb.injective strips.2.2
      cases r <;> cases s
      · exact (ne rfl).elim
      · exact d
      · exact d.symm
      exact (ne rfl).elim
    exact (apart _ _ e).mono (sub _) (sub _)
  have unique {i z w} (hz : z ∈ A.body i) (e : f (A.piece i z) = f w) : A.piece i z = w := by
    by_contra ne
    obtain ⟨j,h⟩ := (locus _).mp ⟨w,ne,e⟩
    have outside (k) : A.piece i z ∉ range (fun s => A.band k (s,halfLevel)) := by
      rintro ⟨s,eq⟩
      exact A.cut k s _ (by change (0:ℝ) < 1/2; norm_num) (by change (1:ℝ)/2 < 1; norm_num)
        i ⟨z,hz,eq.symm⟩
    rw [← (g j).left.center,← (g j).right.center] at h
    exact h.elim (outside (j,false)) (outside (j,true))
  let piece i := f ∘ A.piece i
  have separate (i j) (ne : i ≠ j) : Disjoint (piece i '' A.body i) (piece j '' A.body j) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    exact disjoint_left.mp (A.piece_apart _ _ ne) ⟨z,hz,rfl⟩ ⟨w,hw,unique hw e⟩
  have start (c : Σ v, A.Holes v) (s) :
      strip (A.labels c) (s,0) = piece c.1 ((A.frame c.1).hole c.2 (diskBoundary s)) := by
    dsimp only [strip,comp_apply]
    rw [north_in,(g _).axis]
    exact congrArg f ((congrFun (A.coord c.2) _).trans (A.outer_bd _ s)).symm
  have finish (k) : range (fun s => strip k (s,1)) =
      range (piece (some (mate k)) ∘ diskBoundary) := by
    have eq : (fun s => strip k (s,1)) = f ∘ (fun s => A.band (mate k) (s,1)) := by
      funext s
      dsimp only [strip,comp_apply]
      rw [north_out,(g _).flip,(g _).axis]
      rfl
    rw [eq,range_comp,A.seam]
    exact (range_comp f _).symm
  let G : SurgeryData X := {
    V := Option (K × Bool)
    holes := A.Holes
    frame := A.frame
    f := piece
    cf := fun v => cf.comp (A.piece_emb v).continuous
    inj := fun v _ hz _ _ h => (A.piece_emb v).injective (unique hz h)
    pairwise := separate
    target := fun c => some (mate (A.labels c))
    uniq := (Option.some_injective _).comp (invol.injective.comp A.labels.injective)
    strip := strip ∘ A.labels
    emb := fun _ => ((g _).box_emb _).comp strips.1
    apart := fun _ _ h => sep _ _ (A.labels.injective.ne h)
    start := start
    finish := fun c => finish (A.labels c)
    contact := by
      rintro c j _ ⟨⟨s,t⟩,rfl⟩ mem
      have same (i) (h : strip (A.labels c) (s,t) ∈ piece i '' A.body i) : j = i :=
        by_contra fun ne => disjoint_left.mp (separate _ _ ne) mem h
      by_cases z : t = 0
      · subst t
        refine .inl ⟨same _ ?_,s,rfl⟩
        rw [start]
        exact mem_image_of_mem _ (((A.frame _).edge _ _).mpr ⟨s,rfl⟩)
      by_cases o : t = 1
      · subst t
        obtain ⟨u,e⟩ := (finish (A.labels c)).subset (mem_range_self s)
        exact .inr ⟨same _ ⟨_,(A.frame _).outside u,e⟩,u,e⟩
      obtain ⟨l,r,d,h⟩ := north_inside t z o
      obtain ⟨w,_,e⟩ := mem
      have mid := (g (A.labels c).1).axis_test (A.labels c).2 s (lo t) (hi t)
        l (r.trans (d.trans h)) (l.trans (r.trans d)) h ⟨A.piece j w,e⟩
      exact (mid.elim r.ne d.ne').elim }
  obtain ⟨d,cap,_⟩ := G.fill univ (subset_univ _)
  have root : none ∈ (univ : Set G.V) \ G.targets univ := by
    refine ⟨mem_univ _,?_⟩
    rintro ⟨c,_,h⟩
    cases h
  obtain ⟨ed,rim,im⟩ := cap none root
  have edge (s) : d none (diskBoundary s) = C s := (rim s).trans (bd s)
  refine ⟨d none,ed,edge,?_,?_⟩
  · intro z hz
    obtain ⟨v,_,⟨w,_,e⟩|⟨c,h⟩⟩ := im (mem_range_self z)
    · rcases disk_cases (A.piece v w) with ⟨s,eq⟩|m
      · exact (no_edge hz s (ed.injective ((edge s).trans
          ((bd s).symm.trans ((congrArg f eq).trans e))))).elim
      exact e ▸ prop _ m
    exact (g _).safe (sub (A.labels ⟨v,c⟩) h)
  intro x hx
  obtain ⟨v,_,⟨w,_,e⟩|⟨c,h⟩⟩ := im hx
  · exact old ⟨A.piece v w,e⟩
  exact inS (A.labels ⟨v,c⟩).1 (A.labels ⟨v,c⟩).2 h

end
end WeakSakuma
end
end

/-! ## GeneralPosition -/
section

/-!
# Relative finite general position in three-space

The vertices in W can move independently. The remaining ones are
fixed. A single choice works for all tetrahedron tests and all
edge-versus-plane direction tests. The three independent displacements
add t to the diagonal. Only finitely many choices are singular.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Filter Topology
noncomputable section

def vol (u v w : R3) : ℝ :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1) +
  u.2.1 * (v.2.2*w.1 - v.1*w.2.2) +
  u.2.2 * (v.1*w.2.1 - v.2.1*w.1)

theorem vol_cont {Y : Type*} [TopologicalSpace Y] {u v w : Y → R3}
    (a : Continuous u) (b : Continuous v) (c : Continuous w) :
    Continuous fun y => vol (u y) (v y) (w y) := by
  unfold vol
  fun_prop

/-- Use the three existing coordinates as the rows of a determinant. -/
def axes : R3 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u := ![u.1,u.2.1,u.2.2]
  map_add' x y := (Matrix.vec3_add x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2).symm
  map_smul' a x := (Matrix.smul_vec3 a x.1 x.2.1 x.2.2).symm

theorem axes_injective : Function.Injective axes := fun _ _ h =>
  Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

open Matrix in
theorem vol_axes (u v w : R3) : vol u v w = axes u ⬝ᵥ axes v ⨯₃ axes w := by
  rw [vec3_dotProduct]
  rfl

variable {V : Type} {W : Set V}

/-- The three heads may move and the three tails avoid all three heads.
The tails may coincide, for example at the base of a tetrahedron. -/
structure Test (W : Set V) where
  i : V
  j : V
  k : V
  a : V
  b : V
  c : V
  wi : i ∈ W
  wj : j ∈ W
  wk : k ∈ W
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  fa : a ≠ i ∧ a ≠ j ∧ a ≠ k
  fb : b ≠ i ∧ b ≠ j ∧ b ≠ k
  fc : c ≠ i ∧ c ≠ j ∧ c ≠ k

instance tests_finite [Finite V] : Finite (Test W) := by
  apply Finite.of_injective (fun e : Test W => (e.i,e.j,e.k,e.a,e.b,e.c))
  rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ eq
  simp only [Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

namespace Test
variable (e : Test W)

def value (p : V → R3) := vol (p e.i-p e.a) (p e.j-p e.b) (p e.k-p e.c)

theorem open_good : IsOpen {p | e.value p ≠ 0} :=
  isOpen_ne_fun (vol_cont ((continuous_apply _).sub (continuous_apply _))
    ((continuous_apply _).sub (continuous_apply _))
    ((continuous_apply _).sub (continuous_apply _))) continuous_const

theorem avoid {U : Set (V → R3)} (op : IsOpen U) {p : V → R3} (hp : p ∈ U) :
    ∃ q ∈ U, EqOn q p Wᶜ ∧ e.value q ≠ 0 := by
  classical
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![axes (p e.i-p e.a),axes (p e.j-p e.b),axes (p e.k-p e.c)]
  let dir (v : V) : R3 := if v = e.i then (1,0,0) else if v = e.j then (0,1,0)
    else if v = e.k then (0,0,1) else 0
  let q (t : ℝ) := p + t • dir
  have near : q ⁻¹' U ∈ 𝓝 0 :=
    (show Continuous q from continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      (op.mem_nhds (by simpa [q] using hp))
  obtain ⟨t,ht,good⟩ := (infinite_of_mem_nhds 0 near).exists_notMem_finite (Matrix.finite_spectrum (-A))
  refine ⟨q t,ht,?_,?_⟩
  · intro v hv
    have i : v ≠ e.i := fun h => hv (h.symm ▸ e.wi)
    have j : v ≠ e.j := fun h => hv (h.symm ▸ e.wj)
    have k : v ≠ e.k := fun h => hv (h.symm ▸ e.wk)
    simp [q,dir,i,j,k]
  have u := spectrum.notMem_iff.mp good
  rw [sub_neg_eq_add,add_comm,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at u
  rw [value,vol_axes,triple_product_eq_det]
  have eq : Matrix.of ![axes (q t e.i-q t e.a),axes (q t e.j-q t e.b),axes (q t e.k-q t e.c)] =
      A + algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) t := by
    simp only [q,Pi.add_apply,Pi.smul_apply,dir,ite_true,ite_eq_right e.ij.symm,ite_eq_right e.ik.symm,
      ite_eq_right e.jk.symm,ite_eq_right e.fa.1,ite_eq_right e.fa.2.1,ite_eq_right e.fa.2.2,ite_eq_right e.fb.1,
      ite_eq_right e.fb.2.1,ite_eq_right e.fb.2.2,ite_eq_right e.fc.1,ite_eq_right e.fc.2.1,ite_eq_right e.fc.2.2,
      smul_zero,add_zero,add_sub_right_comm]
    have add (a b c d f g : Fin 3 → ℝ) :
        Matrix.of ![a,b,c] + Matrix.of ![d,f,g] = Matrix.of ![a+d,b+f,c+g] :=
      congrArg Matrix.of (Matrix.vec3_add a b c d f g)
    rw [Matrix.algebraMap_eq_diagonal,Matrix.diagonal_fin_three,add]
    simp [axes]
  exact (congrArg Matrix.det eq).trans_ne u

end Test

def Generic (W : Set V) (p : V → R3) := ∀ e : Test W, e.value p ≠ 0

theorem simultaneous [Finite V] (W : Set V) {U : Set (V → R3)}
    (op : IsOpen U) {p : V → R3} (hp : p ∈ U) :
    ∃ q ∈ U, EqOn q p Wᶜ ∧ Generic W q := by
  have aux (S : Set (Test W)) (finite : S.Finite) :
      ∃ q ∈ U, EqOn q p Wᶜ ∧ ∀ e ∈ S, e.value q ≠ 0 := by
    induction S,finite using Set.Finite.induction_on with
    | empty => exact ⟨p,hp,fun _ _ => rfl,by simp⟩
    | @insert e S _ fin ih =>
      obtain ⟨q,hq,eq,g⟩ := ih
      have isopen : IsOpen (U ∩ ⋂ a ∈ S, {x | a.value x ≠ 0}) :=
        op.inter (fin.isOpen_biInter fun a _ => a.open_good)
      obtain ⟨r,⟨hr,good⟩,er,gr⟩ := e.avoid isopen
        (p := q) ⟨hq,mem_iInter₂.mpr g⟩
      refine ⟨r,hr,er.trans eq,fun a ha => ?_⟩
      rcases mem_insert_iff.mp ha with rfl|h
      · exact gr
      exact mem_iInter₂.mp good a h
  obtain ⟨q,hq,eq,g⟩ := aux univ finite_univ
  exact ⟨q,hq,eq,fun e => g e (mem_univ e)⟩

end
end WeakSakuma.Position
end
end

/-! ## Stability -/
section

/-!
# Stability of embeddings in a common system of affine coordinates

When two distinct points have equal images, remove the common mass in
their barycentric coordinates and rescale. This produces two points in
disjoint faces with equal projected images. The straight paths to the
new points still have equal projected images, hence their lifts from
the original collision agree throughout. The remaining pairs form a
compact set independent of the vertex positions.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function StarGraph
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} [TopologicalSpace X] [T2Space X]

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def affine (p : V → E) (x : ↥K.points) := ∑ i, x.val i • p i

def separated (K : Tower.Complex V) : Set (↥K.points × ↥K.points) :=
  {z | ∀ i, z.1.val i = 0 ∨ z.2.val i = 0}

theorem compact_separated (K : Tower.Complex V) : IsCompact (separated K) := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  have h : separated K = ⋂ i, {z : ↥K.points × ↥K.points | z.1.val i = 0} ∪
      {z | z.2.val i = 0} := by ext z; simp [separated]
  rw [h]
  apply IsClosed.isCompact
  refine isClosed_iInter fun i => ?_
  exact (isClosed_eq ((continuous_apply i).comp continuous_fst.subtype_val) continuous_const).union
    (isClosed_eq ((continuous_apply i).comp continuous_snd.subtype_val) continuous_const)

theorem separated_ne {x y : ↥K.points} (h : (x,y) ∈ separated K) : x ≠ y := by
  rintro rfl
  have zero (i) : x.val i = 0 := (h i).elim id id
  have one := K.total _ x.property
  simp [zero] at one

theorem common_lt {x y : ↥K.points} (hne : x ≠ y) : shared x y < 1 := by
  have le := shared_le x y
  by_contra! h
  have eq := le.antisymm h
  have same (u : ↥K.points) (a : ∀ i, min (x.val i) (y.val i) ≤ u.val i) (i : V) :
      min (x.val i) (y.val i) = u.val i := by
    apply (a i).eq_of_not_lt
    intro lt
    have s := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => a j) ⟨i,Finset.mem_univ _,lt⟩
    exact s.ne (eq.trans (K.total _ u.property).symm)
  exact hne (Subtype.ext (funext fun i =>
    (same x (fun _ => min_le_left _ _) i).symm.trans (same y (fun _ => min_le_right _ _) i)))

def trim (x : ↥K.points) (b : V → ℝ) (b0 : ∀ i, 0 ≤ b i) (le : ∀ i, b i ≤ x.val i)
    (h : ∑ i, b i < 1) : ↥K.points :=
  ⟨fun i => (x.val i-b i)/(1-∑ i, b i),by
    apply K.face _ x.property
    · exact fun i => div_nonneg (sub_nonneg.mpr (le i)) (sub_nonneg.mpr h.le)
    · simp only [div_eq_mul_inv,← Finset.sum_mul]
      rw [← div_eq_mul_inv,Finset.sum_sub_distrib,K.total _ x.property,
        div_self (sub_pos.mpr h).ne']
    intro i hi
    have z := (le i).trans_eq hi
    simp [hi,z.antisymm (b0 i)]⟩

theorem trim_support {x : ↥K.points} {b : V → ℝ} (b0 : ∀ i, 0 ≤ b i)
    (le : ∀ i, b i ≤ x.val i) (h : ∑ i, b i < 1) (i : V) (hi : x.val i = 0) :
    (trim x b b0 le h).val i = 0 := by
  have z := (le i).trans_eq hi
  simp [trim,hi,z.antisymm (b0 i)]

theorem trim_affine {x : ↥K.points} {b : V → ℝ} (b0 : ∀ i, 0 ≤ b i)
    (le : ∀ i, b i ≤ x.val i) (h : ∑ i, b i < 1) (p : V → E) :
    affine p (trim x b b0 le h) =
    (1-∑ i, b i)⁻¹ • (affine p x - ∑ i, b i • p i) := by
  simp only [affine,trim,div_eq_inv_mul,mul_smul,sub_smul,Finset.smul_sum,
    smul_sub,Finset.sum_sub_distrib]

theorem affine_line (p : V → E) (x y : ↥K.points) (s : SameFace x y)
    (t : I) : affine p (line x y s t) = (1-t.val) • affine p x + t.val • affine p y := by
  simp only [affine,line,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

omit [AddCommGroup E] [Module ℝ E] in
theorem local_unique {q : X → E} (loc : IsLocallyInjective q) {a b : I → X}
    (ca : Continuous a) (cb : Continuous b) (eq : ∀ t, q (a t) = q (b t))
    (start : a 0 = b 0) : a 1 = b 1 :=
  congrFun ((T2Space.isSeparatedMap q).eq_of_comp_eq loc ca cb (funext eq) 0 start) 1

theorem injective_of_separated {q : X → E} (loc : IsLocallyInjective q)
    {u : ↥K.points → X} (cu : Continuous u) {p : V → E}
    (aff : ∀ x, q (u x) = affine p x)
    (dis : ∀ z ∈ separated K, u z.1 ≠ u z.2) : Injective u := by
  intro x y eq
  by_contra ne
  let b := fun i => min (x.val i) (y.val i)
  have b0 : ∀ i, 0 ≤ b i := fun i => le_min (K.nonneg _ x.property i) (K.nonneg _ y.property i)
  have bx : ∀ i, b i ≤ x.val i := fun i => min_le_left _ _
  have by' : ∀ i, b i ≤ y.val i := fun i => min_le_right _ _
  have h : ∑ i, b i < 1 := common_lt ne
  let x' := trim x b b0 bx h
  let y' := trim y b b0 by' h
  have apart : (x',y') ∈ separated K := by
    intro i
    rcases le_total (x.val i) (y.val i) with l|l
    · left; simp [x',trim,b,min_eq_left l]
    right; simp [y',trim,b,min_eq_right l]
  have eq₁ : affine p x = affine p y := (aff _).symm.trans ((congrArg q eq).trans (aff _))
  have eq₂ : affine p x' = affine p y' := by
    unfold x' y'
    rw [trim_affine,trim_affine,eq₁]
  have sx := same_of_sub (y := x') (trim_support b0 bx h)
  have sy := same_of_sub (y := y') (trim_support b0 by' h)
  have cx : Continuous (fun t => u (line x x' sx t)) :=
    cu.comp (continuous_line continuous_const continuous_const continuous_id (fun _ => sx))
  have cy : Continuous (fun t => u (line y y' sy t)) :=
    cu.comp (continuous_line continuous_const continuous_const continuous_id (fun _ => sy))
  have same := local_unique loc cx cy (by
    intro t
    rw [aff,aff,affine_line,affine_line,eq₁,eq₂]) (by simpa)
  exact dis _ apart (by simpa only [line_one] using same)

end
end WeakSakuma.Position
end
end

/-! ## AffineOpen -/
section

/-!
# Open control of all disjoint pairs and all fixed coordinates
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function
noncomputable section
variable {V X : Type} [Fintype V] {K : Tower.Complex V} [TopologicalSpace X] [T2Space X]

theorem separated_near {f : C(↥K.points,X)} (inj : Injective f) :
    ∃ U : Set C(↥K.points,X), IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U,
      ∀ z ∈ separated K, g z.1 ≠ g z.2 := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  let N := {p : C(↥K.points,X) × (↥K.points × ↥K.points) | p.1 p.2.1 ≠ p.1 p.2.2}
  have op : IsOpen N :=
    isOpen_ne_fun (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
      (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd))
  have sub : ({f} : Set C(↥K.points,X)) ×ˢ separated K ⊆ N := by
    rintro ⟨g,x,y⟩ ⟨hg,hs⟩ h
    change g = f at hg
    subst g
    exact separated_ne hs (inj h)
  obtain ⟨U,_,o,_,m,n,s⟩ := generalized_tube_lemma isCompact_singleton (compact_separated K) op sub
  exact ⟨U,o,m rfl,fun g hg z hz => s (show (g,z) ∈ _ from ⟨hg,n hz⟩)⟩

theorem stable {q : X → R3} (loc : IsLocallyInjective q)
    {f : C(↥K.points,X)} (inj : Injective f) :
    ∃ U : Set C(↥K.points,X), IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, ∀ p : V → R3,
      (∀ x, q (g x) = affine p x) → IsClosedEmbedding g := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨U,o,m,h⟩ := separated_near inj
  exact ⟨U,o,m,fun g hg p a => g.continuous.isClosedEmbedding
    (injective_of_separated loc g.continuous a (h g hg))⟩

def realization (K : Tower.Complex V) (p : V → R3) : C(↥K.points,R3) :=
  ⟨affine p,by unfold affine; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

theorem realization_cont (K : Tower.Complex V) : Continuous (realization K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (V → R3) × ↥K.points => ∑ i, z.2.val i • z.1 i)
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd.subtype_val).smul
    ((continuous_apply i).comp continuous_fst)

theorem realization_fixed {p r : V → R3} {W : Set V} (same : EqOn r p Wᶜ)
    (x : ↥K.points) (hx : ∀ i ∈ W, x.val i = 0) :
    realization K r x = realization K p x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ W
  · simp only [hx i h,zero_smul]
  rw [same (show i ∈ Wᶜ from h)]

theorem general_near (W : Set V) (p : V → R3)
    {N : Set C(↥K.points,R3)} (op : IsOpen N) (mem : realization K p ∈ N) :
    ∃ r : V → R3, Generic W r ∧ realization K r ∈ N ∧
      ∀ x : ↥K.points, (∀ i ∈ W, x.val i = 0) → realization K r x = realization K p x := by
  obtain ⟨r,m,h,g⟩ := simultaneous W (op.preimage (realization_cont K)) (p := p) mem
  exact ⟨r,g,m,realization_fixed h⟩

end
end WeakSakuma.Position
end
end

/-! ## Descent -/
section

/-!
# Descent through a tower

If an embedded disk at the top fails to give one at the bottom, there is
a specific first failing projection in that same tower. The failure
persists for every embedded representative upstairs with the same
projected rim and interior constraint. For each such representative the
double locus is nonempty, compact, free of triple points and bounded
away from the rim. Any realization by the indicated crossing charts and
source cuts contradicts failure by simultaneous surgery.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Radial
noncomputable section

section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X}

structure Upstairs (p : ConnectedCover X) (a : T → X) (U : Set X) where
  d : StandardDisk → p.E
  emb : IsClosedEmbedding d
  edge : ∀ s, p.q (d (diskBoundary s)) = a s
  inside : ∀ z : StandardDisk, ‖z.val‖ < 1 → p.q (d z) ∈ U

namespace Upstairs
variable (D : Upstairs p a U)
def shadow := p.q ∘ D.d

omit [T2Space X] in
theorem continuous : Continuous D.shadow := p.cov.continuous.comp D.emb.continuous

omit [T2Space X] in
theorem locally : IsLocallyInjective D.shadow :=
  local_comp D.emb.continuous (fun _ =>
    ⟨univ,isOpen_univ,mem_univ _,D.emb.injective.injOn⟩)
    p.cov.isLocalHomeomorph.isLocallyInjective

end Upstairs
end

section
variable {D : Type} [TopologicalSpace D] {A S : Stage D}

/-- Projecting the rim to the initial space detects both equality and
the old boundary. -/
theorem rim_at_level (q : Projection S A) (l : T → D) (O : Set S.X)
    (ia : Injective (S.f ∘ l)) (oa : ∀ s, S.f (l s) ∉ O) :
    Injective (A.f ∘ l) ∧ ∀ s, (A.f ∘ l) s ∉ regularPart q.q O :=
  ⟨fun {s t} e => ia ((q.proj _).symm.trans ((congrArg q.q e).trans (q.proj _))),
   fun s h => oa s (by rw [← q.proj]; exact h.1)⟩

end
end
end WeakSakuma
end
end

/-! ## PerturbDisk -/
section

/-!
# Relative general position upstairs

Move only vertices whose whole stars lie in the chosen compact set.
The Euclidean perturbation lifts through local charts, remains an
embedding, and can be required to lie in any compact-open neighborhood.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower StarGraph
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} [TopologicalSpace X] [T2Space X]

theorem perturb_embedding {q : X → R3} (cq : Continuous q) (loc : IsLocallyInjective q)
    {U : Set X} (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (f : C(↥K.points,X)) (inj : Injective f) (p : V → R3) (aff : ∀ x, q (f x) = affine p x)
    {B : Set ↥K.points} (compact : IsCompact B) (inside : MapsTo f B U)
    {W : Set V} (fixed : ∀ x : ↥K.points, x ∉ B → ∀ i ∈ W, x.val i = 0)
    {N : Set C(↥K.points,X)} (on' : IsOpen N) (mem : f ∈ N) :
    ∃ g ∈ N, IsClosedEmbedding g ∧ EqOn g f Bᶜ ∧ MapsTo g B U ∧
      ∃ r : V → R3, Generic W r ∧ ∀ x, q (g x) = affine r x := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨S,os,ms,emb⟩ := stable loc inj
  obtain ⟨L,ol,ml,lift⟩ := Perturb.relative_lift cq home op f compact inside
    (on'.inter os) (show f ∈ N ∩ S from ⟨mem,ms⟩)
  have eq : (⟨q ∘ f,cq.comp f.continuous⟩ : C(↥K.points,R3)) = realization K p :=
    ContinuousMap.ext aff
  rw [eq] at ml
  obtain ⟨r,gen,mr,fix⟩ := general_near W p ol ml
  obtain ⟨g,⟨mg,sg⟩,proj,hg,hb⟩ := lift _ mr
    (fun x hx => (fix x (fixed x hx)).trans (aff x).symm)
  have gg : ∀ x, q (g x) = affine r x := congrFun proj
  exact ⟨g,mg,emb g sg r gg,hg,hb,r,gen,gg⟩

section Cover
variable {p : ConnectedCover X} {a : T → X} {U : Set X}
  {D : Upstairs p a U}

omit [T2Space X] in
/-- A closed collar with no double points stays clear under small changes
of the lifted map. The deck translation keeps the diagonal out of the
closed collision test. -/
theorem clear_near (two : p.Two) (D : Upstairs p a U)
    {b : ℝ} (clear : ∀ z w : StandardDisk, b ≤ ‖z.val‖ → D.shadow z = D.shadow w → z = w) :
    ∃ N : Set C(StandardDisk,p.E), IsOpen N ∧ (⟨D.d,D.emb.continuous⟩ : C(StandardDisk,p.E)) ∈ N ∧
      ∀ g ∈ N, Injective g → ∀ z w : StandardDisk, b ≤ ‖z.val‖ →
        p.q (g z) = p.q (g w) → z = w := by
  obtain ⟨τ,_,free,proj⟩ := double_deck p.cov (other_lift two)
  let S := {s : StandardDisk × StandardDisk | b ≤ ‖s.1.val‖}
  have hs : IsCompact S := (isClosed_le continuous_const continuous_fst.subtype_val.norm).isCompact
  let left := fun x : C(StandardDisk,p.E) × StandardDisk × StandardDisk => τ (x.1 x.2.1)
  let right := fun x : C(StandardDisk,p.E) × StandardDisk × StandardDisk => x.1 x.2.2
  have op : IsOpen {x | left x ≠ right x} :=
    isOpen_ne_fun (τ.continuous.comp (continuous_eval.comp
      (continuous_fst.prodMk continuous_snd.fst)))
        (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd))
  let d : C(StandardDisk,p.E) := ⟨D.d,D.emb.continuous⟩
  have sub : ({d} : Set C(StandardDisk,p.E)) ×ˢ S ⊆ {x | left x ≠ right x} := by
    rintro ⟨g,z,w⟩ ⟨hg,h⟩ e
    change g = d at hg
    subst g
    change τ (D.d z) = D.d w at e
    have zz := clear z w h ((proj _ _).mpr (.inr e))
    exact free _ (e.trans (congrArg D.d zz.symm))
  obtain ⟨N,_,on',_,m,n,h⟩ := generalized_tube_lemma isCompact_singleton hs op sub
  refine ⟨N,on',m rfl,fun g mg ig z w hz eq => ?_⟩
  exact ig (((proj _ _).mp eq).resolve_right (h (show (g,z,w) ∈ _ from ⟨mg,n hz⟩)))

end Cover
end
end WeakSakuma.Position
end
end

/-! ## FaceTests -/
section

/-! Three transverse directions determine all three coefficients. -/
@[expose] public section
namespace WeakSakuma.Position
open Matrix
noncomputable section

theorem vol_cycle (u v w : R3) : vol u v w = vol v w u := by
  rw [vol_axes,vol_axes,triple_product_permutation]

theorem vol_rev (u v w t : R3) : vol (u - v) w t = -vol (v - u) w t := by
  rw [vol_axes,vol_axes,← neg_sub v u,map_neg,neg_dotProduct]

theorem vol_repeat (u v : R3) : vol u v v = 0 := by rw [vol_axes,cross_self,dotProduct_zero]

theorem volume_coordinates {U V W X : R3} {s t r : ℝ}
    (eq : X = s • U + t • V - r • W) (h : vol U V W ≠ 0) :
    vol X V W / vol U V W = s ∧ vol U X W / vol U V W = t ∧
      -(vol U V X / vol U V W) = r := by
  rw [vol_cycle U X W,vol_cycle U V X,vol_cycle V X U,eq,
    div_eq_iff h,div_eq_iff h,← neg_div,div_eq_iff h]
  simp only [vol_axes,map_sub,map_add,map_smul,sub_dotProduct,add_dotProduct,smul_dotProduct,
    dot_self_cross,dot_cross_self,smul_eq_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub,neg_neg]
  rw [triple_product_permutation (axes V) (axes W) (axes U),
    triple_product_permutation (axes W) (axes U) (axes V)]
  simp

theorem transverse_zero {U V W : R3} {s t r : ℝ}
    (h : vol U V W ≠ 0) (eq : (0 : R3) = s • U + t • V - r • W) :
    s = 0 ∧ t = 0 ∧ r = 0 := by
  simpa [vol_axes,eq_comm] using volume_coordinates eq h

end
end WeakSakuma.Position
end
end

/-! ## Mesh -/
section

/-!
# Positioning the actual disk in a two-sheeted cover
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
    {a : T → X} {U : Set X} {q : X → R3} {D : Upstairs p a U}

/-- A triangulation in the projected coordinates. W lists movable
vertices. They include every face that can take part in a collision
but their stars avoid a smaller collar of the boundary. -/
structure Mesh (q : X → R3) (D : Upstairs p a U) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ 3
  coord : StandardDisk ≃ₜ ↥K.points
  v : V → R3
  linear : ∀ z, q (D.shadow z) = affine v (coord z)
  W : Set V
  b : ℝ
  c : ℝ
  lt : b < c
  small : c < 1
  clear : ∀ z w : StandardDisk, b ≤ ‖z.val‖ → D.shadow z = D.shadow w → z = w
  fixed : ∀ z : StandardDisk, c < ‖z.val‖ → ∀ i ∈ W, (coord z).val i = 0
  free : ∀ z : StandardDisk, ‖z.val‖ < b → ∀ i, (coord z).val i ≠ 0 → i ∈ W

attribute [instance] Mesh.finite

namespace Mesh
variable (M : Mesh q D)

/-- No double point meets the closed boundary collar. -/
def Protected (E : Upstairs p a U) : Prop :=
  ∀ z w : StandardDisk, M.b ≤ ‖z.val‖ → E.shadow z = E.shadow w → z = w

omit [T2Space X] in
/-- Choose the perturbation inside the neighborhood that keeps the collar clear. -/
theorem position (two : p.Two) (cq : Continuous q) (loc : IsLocallyInjective q)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) :
    ∃ E : Upstairs p a U, M.Protected E ∧
      ∃ v, Generic M.W v ∧ ∀ z, q (E.shadow z) = affine v (M.coord z) := by
  letI : CompactSpace ↥M.K.points := isCompact_iff_compactSpace.mp M.K.compact
  let f : C(↥M.K.points,p.E) := ⟨D.d ∘ M.coord.symm,D.emb.continuous.comp M.coord.symm.continuous⟩
  let back := fun g : C(↥M.K.points,p.E) => g.comp (⟨M.coord,M.coord.continuous⟩ : C(StandardDisk,↥M.K.points))
  have cb : Continuous back := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp (continuous_fst.prodMk (M.coord.continuous.comp continuous_snd))
  have bf : back f = ⟨D.d,D.emb.continuous⟩ := by
    apply ContinuousMap.ext
    intro z
    exact congrArg D.d (M.coord.symm_apply_apply z)
  obtain ⟨G,oG,hG,safe⟩ := clear_near two D M.clear
  have nb : f ∈ back ⁻¹' G := by rwa [mem_preimage,bf]
  let B := {x : ↥M.K.points | ‖(M.coord.symm x).val‖ ≤ M.c}
  have compact : IsCompact B :=
    (isClosed_le M.coord.symm.continuous.subtype_val.norm continuous_const).isCompact
  have inside : MapsTo f B (p.q ⁻¹' U) :=
    fun _ hx => D.inside _ (lt_of_le_of_lt hx M.small)
  have fixed (x : ↥M.K.points) (hx : x ∉ B) : ∀ i ∈ M.W, x.val i = 0 := by
    have t := M.fixed (M.coord.symm x) (lt_of_not_ge hx)
    rwa [M.coord.apply_symm_apply] at t
  have aff (x : ↥M.K.points) : (q ∘ p.q) (f x) = affine M.v x := by
    have t := M.linear (M.coord.symm x)
    rwa [M.coord.apply_symm_apply] at t
  have proj : IsLocalHomeomorphOn p.q (p.q ⁻¹' U) :=
    fun x _ => p.cov.isLocalHomeomorph x
  have li := local_comp p.cov.continuous p.cov.isLocalHomeomorph.isLocallyInjective loc
  obtain ⟨g,gg,eg,eq,into,r,gen,affg⟩ :=
    perturb_embedding (cq.comp p.cov.continuous) li
      (home.comp proj (fun _ h => h)) (op.preimage p.cov.continuous)
      f (D.emb.injective.comp M.coord.symm.injective) M.v aff compact inside fixed
      (oG.preimage cb) nb
  have keep (z : StandardDisk) (hz : M.c < ‖z.val‖) : back g z = D.d z := by
    have h : M.coord z ∉ B := by
      change ¬ ‖(M.coord.symm (M.coord z)).val‖ ≤ M.c
      rwa [M.coord.symm_apply_apply,not_le]
    exact (eq h).trans (congrArg D.d (M.coord.symm_apply_apply z))
  have emb : IsClosedEmbedding (back g) :=
    (back g).continuous.isClosedEmbedding (eg.injective.comp M.coord.injective)
  have bd (s) : p.q (back g (diskBoundary s)) = a s := by
    rw [keep,D.edge]
    simpa [diskBoundary,diskPoint_norm] using M.small
  have od (z : StandardDisk) (hz : ‖z.val‖ < 1) : p.q (back g z) ∈ U := by
    rcases le_or_gt ‖z.val‖ M.c with le|lt
    · have h : M.coord z ∈ B := by
        change ‖(M.coord.symm (M.coord z)).val‖ ≤ M.c
        rwa [M.coord.symm_apply_apply]
      exact into h
    rw [keep _ lt]
    exact D.inside z hz
  let E : Upstairs p a U := ⟨back g,emb,bd,od⟩
  exact ⟨E,safe _ gg emb.injective,r,gen,fun z => affg (M.coord z)⟩

end Mesh
end
end WeakSakuma.Position
end
end

/-! ## TriangleMap -/
section

/-! # Triangulated maps with no size or collar condition -/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Tower Function Radial
noncomputable section

/-- There is no requirement that distinct triangles have disjoint images.
The coordinates on the source are topological. -/
structure TriangleMap (f : StandardDisk → R3) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ 3
  coord : StandardDisk ≃ₜ ↥K.points
  v : V → R3
  linear : ∀ z, f z = affine v (coord z)

attribute [instance] TriangleMap.finite

end
end WeakSakuma.Position
end
end

/-! ## DoubleBlocks -/
section

/-! # Ordered pairs of barycentric coordinates of a double point -/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V]

def supported (S : Finset V) (x : V → ℝ) : Prop := ∀ i ∉ S, x i = 0
def present (K : Tower.Complex V) (S : Finset V) : Prop :=
  ∃ x ∈ K.points, ∀ i ∈ S, x i ≠ 0

def combine (v : V → R3) (x : V → ℝ) : R3 := ∑ i, x i • v i

theorem mix_combine (v : V → R3) (a b : ℝ) (x y : V → ℝ) :
    combine v (a • x + b • y) = a • combine v x + b • combine v y := by
  simp only [combine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem unit_core [DecidableEq V] {K : Tower.Complex V} {S : Finset V}
    (s : present K S) {i : V} (hi : i ∈ S) : Tower.Complex.vertex i ∈ K.core S := by
  obtain ⟨z,hz,supp⟩ := s
  exact ⟨K.vertex_mem hz (supp i hi),fun j h => ite_eq_right (fun e : j = i => h (e.symm ▸ hi))⟩

def facePair (K : Tower.Complex V) (v : V → R3) (S T : Finset V) :
    Set ((V → ℝ) × (V → ℝ)) :=
  {z | z.1 ∈ K.core S ∧ z.2 ∈ K.core T ∧ combine v z.1 = combine v z.2}

def pairCoords {K : Tower.Complex V} (e : StandardDisk ≃ₜ ↥K.points)
    (z : StandardDisk × StandardDisk) := ((e z.1).val, (e z.2).val)

def doubleCoords {K : Tower.Complex V} {X : Type} (e : StandardDisk ≃ₜ ↥K.points)
    (g : StandardDisk → X) := pairCoords e '' collisions g

def admissible (K : Tower.Complex V) (W : Set V) (S T : Finset V) : Prop :=
  present K S ∧ present K T ∧ (↑S : Set V) ⊆ W ∧ (↑T : Set V) ⊆ W ∧
  Disjoint S T
end
end WeakSakuma.Position
end
end

/-! ## ConvexPair -/
section

/-!
# Convex compact pieces of the double locus

A present set of labels belongs to a common simplex. Its barycentric
core is therefore convex. Equality of the two projected points cuts
the product of two cores by a closed linear condition.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V]

theorem core_convex {K : Tower.Complex V} {S : Finset V} (s : present K S) :
    Convex ℝ (K.core S) := by
  obtain ⟨z,hz,full⟩ := s
  intro x hx y hy a b ha hb ab
  have support (i : V) (hi : i ∉ S) : (a • x + b • y) i = 0 := by
    simp [hx.2 i hi,hy.2 i hi]
  exact ⟨K.mix hz hx.1 hy.1 ha hb ab (fun i hi => support i (fun h => full i h hi)),support⟩

theorem facePair_convex {K : Tower.Complex V} {S T : Finset V} (v : V → R3)
    (s : present K S) (t : present K T) : Convex ℝ (facePair K v S T) := by
  intro x hx y hy a b ha hb ab
  refine ⟨core_convex s hx.1 hy.1 ha hb ab,core_convex t hx.2.1 hy.2.1 ha hb ab,?_⟩
  change combine v (a • x.1 + b • y.1) = combine v (a • x.2 + b • y.2)
  rw [mix_combine,mix_combine,hx.2.2,hy.2.2]

theorem facePair_compact (K : Tower.Complex V) (v : V → R3) (S T : Finset V) :
    IsCompact (facePair K v S T) := by
  have cont : Continuous (combine v) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have cl : IsClosed {z : (V → ℝ) × (V → ℝ) | combine v z.1 = combine v z.2} :=
    isClosed_eq (cont.comp continuous_fst) (cont.comp continuous_snd)
  have eq : facePair K v S T =
      (K.core S ×ˢ K.core T) ∩ {z | combine v z.1 = combine v z.2} := by
    ext z
    exact and_assoc.symm
  rw [eq]
  exact ((K.core_compact S).prod (K.core_compact T)).inter_right cl

end
end WeakSakuma.Position
end
end

/-! ## WholePair -/
section

/-!
# Propagating a double point over a pair of faces

The coordinate projections of a convex pair of faces give two lifts of
the same map into three-space. If the lifts agree at one point then they
agree throughout the pair. Applying uniqueness again to the disk maps excludes every diagonal point.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
open scoped Classical
variable {V X : Type} [Fintype V] {K : Tower.Complex V} {S T : Finset V}

variable [TopologicalSpace X] [T2Space X]

theorem whole_pair (e : StandardDisk ≃ₜ ↥K.points) {g : StandardDisk → X} {q : X → R3}
    (v : V → R3) (cg : Continuous g) (lg : IsLocallyInjective g) (loc : IsLocallyInjective q)
    (linear : ∀ z, q (g z) = affine v (e z)) (s : present K S) (t : present K T)
    {z w : StandardDisk} (ne : z ≠ w) (same : g z = g w)
    (hit : pairCoords e (z,w) ∈ facePair K v S T) :
    Disjoint S T ∧ facePair K v S T ⊆ doubleCoords e g := by
  let A := facePair K v S T
  let : PreconnectedSpace ↥A := isPreconnected_iff_preconnectedSpace.mp
    (facePair_convex v s t).isPreconnected
  let a : ↥A → StandardDisk := fun p => e.symm ⟨p.val.1,p.property.1.1⟩
  let b : ↥A → StandardDisk := fun p => e.symm ⟨p.val.2,p.property.2.1.1⟩
  have ca : Continuous a := e.symm.continuous.comp (continuous_subtype_val.fst.subtype_mk _)
  have cb : Continuous b := e.symm.continuous.comp (continuous_subtype_val.snd.subtype_mk _)
  have eq : q ∘ (g ∘ a) = q ∘ (g ∘ b) := by
    funext p
    simp only [comp_apply,a,b,linear,e.apply_symm_apply]
    exact p.property.2.2
  let y : ↥A := ⟨_,hit⟩
  have start : g (a y) = g (b y) := by
    change g (e.symm (e z)) = g (e.symm (e w))
    simpa
  have lifts := (T2Space.isSeparatedMap q).eq_of_comp_eq loc (cg.comp ca) (cg.comp cb) eq y start
  have diff (p : ↥A) : a p ≠ b p := by
    intro h
    have e' : e.symm (e z) = e.symm (e w) :=
      congrFun ((T2Space.isSeparatedMap g).eq_of_comp_eq lg ca cb lifts p h) y
    exact ne (by simpa using e')
  constructor
  · exact Finset.disjoint_left.mpr fun i hi hj =>
      diff ⟨(Tower.Complex.vertex i,Tower.Complex.vertex i),unit_core s hi,unit_core t hj,rfl⟩ rfl
  intro p hp
  let u : ↥A := ⟨p,hp⟩
  refine ⟨(a u,b u),⟨diff u,congrFun lifts u⟩,?_⟩
  simp only [pairCoords,a,b,e.apply_symm_apply]
  rfl

end
end WeakSakuma.Position
end
end

/-! ## FaceControl -/
section

/-!
# Control on the closed triangles around a collision

Every face containing an interior collision has movable vertices when
the protected collar is respected. Two faces above a double point cannot
share a vertex. If they did, uniqueness of lifts, starting at that vertex,
would identify the two source points.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
open scoped Classical
noncomputable section
variable {V X : Type} [Fintype V] {K : Tower.Complex V} {S T : Finset V}

def coeffs (x : V → ℝ) : Finset V := Finset.univ.filter fun i => x i ≠ 0

@[simp] theorem coeffs_mem {x : V → ℝ} {i : V} : i ∈ coeffs x ↔ x i ≠ 0 := by
  simp [coeffs]

def facetsAt (K : Tower.Complex V) (x : V → ℝ) :=
  {S : Finset V | S.card = 3 ∧ coeffs x ⊆ S ∧ present K S}

theorem core_of_coeffs {x : V → ℝ} (h : x ∈ K.points) (sub : coeffs x ⊆ S) :
    x ∈ K.core S :=
  ⟨h,fun _ hi => by_contra (fun n => hi (sub (coeffs_mem.mpr n)))⟩

variable [TopologicalSpace X] [T2Space X]

variable {p : ConnectedCover X} {a : WeakSakuma.T → X} {U : Set X}
  {q : X → R3} {D E : Upstairs p a U} (M : Mesh q D)

omit [T2Space X] in
theorem Mesh.movable (z : StandardDisk) (hz : ‖z.val‖ < M.b)
    {S : Finset M.V} (h : S ∈ facetsAt M.K (M.coord z).val) : (↑S : Set M.V) ⊆ M.W := by
  have op : IsOpen {x : ↥M.K.points | ‖(M.coord.symm x).val‖ < M.b} :=
    isOpen_lt M.coord.symm.continuous.subtype_val.norm continuous_const
  have mem : ‖(M.coord.symm (M.coord z)).val‖ < M.b := by simpa
  obtain ⟨u,hu,full⟩ := h.2.2
  have near := op.mem_nhds mem
  rw [IsInducing.subtypeVal.nhds_eq_comap,mem_comap] at near
  obtain ⟨U,hU,s⟩ := near
  obtain ⟨y,hy,m,keep⟩ := M.K.near_face (M.coord z).property hu
    (fun i e => by_contra fun n => full i (h.2.1 (coeffs_mem.mpr n)) e) hU
  intro i hi
  exact M.free _ (s (show (⟨y,m⟩ : ↥M.K.points) ∈ Subtype.val ⁻¹' U from hy)) _ (by
    rw [M.coord.apply_symm_apply]
    exact fun e => full i hi ((keep i).mp e))

end
end WeakSakuma.Position
end
end

/-! ## PlanarOpen -/
section

/-!
# Openness in the plane

A nonvanishing map of the closed square into the plane has a
continuous real lift of its direction. The intermediate value
theorem gives equal lifts at an antipodal pair on the boundary.
Consequently a map that is odd on the boundary has a zero.

For an injective map F of the square, the difference
F(x) - F(-a(x) x) vanishes only at the center. Here a is zero
on the inner half-square and one on the rim. The difference
stays away from zero on the outer annulus. A small change in
the second value, tapered to zero at the rim, must therefore
create its zero on the inner half-square. This proves openness.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Metric Function
noncomputable section

namespace PlanarOpen

private abbrev Disk := ↥(closedBall (0 : ℝ × ℝ) 1)

private theorem bound (x : Disk) : ‖x.val‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using x.property

private theorem antipodes (a : Disk → ℝ) (ca : Continuous a) :
    ∃ x y : Disk, ‖x.val‖ = 1 ∧ y.val = -x.val ∧ a x = a y := by
  let q (t : I) : ℝ × ℝ := squareParam (t.val / 2)
  have cq : Continuous q :=
    squareParam_cont.comp (continuous_subtype_val.div_const _)
  have n (t : I) : ‖q t‖ = 1 := by
    have m : t.val / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.property.1 (by norm_num),by linarith [t.property.2]⟩
    simpa only [q,mem_sphere,dist_zero_right] using squareParam_mem m
  let x (t : I) : Disk := ⟨q t,by simp [mem_closedBall,n]⟩
  let y (t : I) : Disk := ⟨-q t,by simp [mem_closedBall,n]⟩
  have cx : Continuous x := cq.subtype_mk _
  have cy : Continuous y := cq.neg.subtype_mk _
  have rev : q 1 = -q 0 := by norm_num [q,squareParam]
  have ex : x 1 = y 0 := Subtype.ext rev
  have ey : y 1 = x 0 := Subtype.ext (show -q 1 = q 0 by rw [rev,neg_neg])
  obtain ⟨t,z⟩ : ∃ t, a (x t) = a (y t) := by
    rcases le_total (a (x 0)) (a (y 0)) with h|h
    · exact intermediate_value_univ₂ (a := 0) (b := 1) (ca.comp cx) (ca.comp cy) h
        (by simpa only [Function.comp_apply,ex,ey] using h)
    exact intermediate_value_univ₂ (a := 1) (b := 0) (ca.comp cx) (ca.comp cy)
      (by simpa only [Function.comp_apply,ex,ey] using h) h
  exact ⟨x t,y t,n t,rfl,z⟩

private theorem odd_zero (g : Disk → ℝ × ℝ) (cg : Continuous g)
    (odd : ∀ x y : Disk, ‖x.val‖ = 1 → y.val = -x.val → g y = -g x) :
    ∃ x, g x = 0 := by
  by_contra h
  have nz (x) : 0 < ‖g x‖ := norm_pos_iff.mpr (fun e => h ⟨x,e⟩)
  let u (x : Disk) := angle (g x) (nz x)
  have cu : Continuous u :=
    square.symm.continuous.comp (((cg.norm.inv₀ (fun x => (nz x).ne')).smul cg).subtype_mk _)
  have : ContractibleSpace Disk :=
    (convex_closedBall (0 : ℝ × ℝ) 1).contractibleSpace ⟨0,by simp⟩
  obtain ⟨a,ca,eq⟩ := real_lift u cu
  obtain ⟨x,y,n,opp,same⟩ := antipodes a ca
  have e := congrArg rim ((eq x).symm.trans ((congrArg modOne same).trans (eq y)))
  simp only [u,rim_angle,odd x y n opp,norm_neg,smul_neg] at e
  have w : (2:ℝ) • (‖g x‖⁻¹ • g x) = 0 := by rw [two_smul,eq_neg_iff_add_eq_zero.mp e]
  have z := (smul_eq_zero.mp w).resolve_left (by norm_num)
  exact (smul_ne_zero (inv_ne_zero (nz x).ne') (norm_pos_iff.mp (nz x))) z

private def weight (x : Disk) : ℝ := max 0 (2*‖x.val‖-1)

private theorem cw : Continuous weight :=
  continuous_const.max ((continuous_const.mul continuous_subtype_val.norm).sub continuous_const)

private theorem w0 (x : Disk) : 0 ≤ weight x := le_max_left _ _
private theorem w1 (x : Disk) : weight x ≤ 1 :=
  max_le zero_le_one (by linarith [bound x])

private def back (x : Disk) : Disk := ⟨-(weight x • x.val),by
  rw [mem_closedBall,dist_zero_right,norm_neg,norm_smul_of_nonneg (w0 x)]
  exact mul_le_one₀ (w1 x) (norm_nonneg _) (bound x)⟩

private theorem back_cont : Continuous back := (cw.smul continuous_subtype_val).neg.subtype_mk _

private def origin : Disk := ⟨0,by simp⟩

private theorem center (f : Disk → ℝ × ℝ) (cf : Continuous f) (i : Injective f) :
    range f ∈ 𝓝 (f origin) := by
  let A := {x : Disk | 1 ≤ 2*‖x.val‖}
  let d (x) := f x - f (back x)
  have cd : Continuous d := cf.sub (cf.comp back_cont)
  have compact : IsCompact A :=
    (isClosed_le continuous_const (continuous_const.mul continuous_subtype_val.norm)).isCompact
  have nonzero : (0 : ℝ × ℝ) ∉ d '' A := by
    rintro ⟨x,hx,z⟩
    have e : x = back x := i (sub_eq_zero.mp z)
    have b : x.val = -(weight x • x.val) := congrArg Subtype.val e
    have w : (1 + weight x) • x.val = 0 := by rw [add_smul,one_smul,eq_neg_iff_add_eq_zero.mp b]
    have y : x.val = 0 := (smul_eq_zero.mp w).resolve_left (by linarith [w0 x])
    change 1 ≤ 2*‖x.val‖ at hx
    norm_num [y] at hx
  obtain ⟨ε,pos,clear⟩ := Metric.mem_nhds_iff.mp
    ((compact.image cd).isClosed.isOpen_compl.mem_nhds nonzero)
  apply Metric.mem_nhds_iff.mpr
  refine ⟨ε,pos,?_⟩
  intro q hq
  let g (x : Disk) := d x - (1-weight x) • (q-f origin)
  have cg : Continuous g := cd.sub ((continuous_const.sub cw).smul continuous_const)
  have rim_eq (x : Disk) (h : ‖x.val‖ = 1) : g x = d x := by norm_num [g,weight,h]
  have odd (x y : Disk) (hx : ‖x.val‖ = 1) (hy : y.val = -x.val) : g y = -g x := by
    have ny : ‖y.val‖ = 1 := by rw [hy,norm_neg,hx]
    have bx : back x = y := Subtype.ext (by norm_num [back,weight,hx,hy])
    have by' : back y = x := Subtype.ext (by norm_num [back,weight,hy,hx])
    rw [rim_eq x hx,rim_eq y ny]
    simp only [d,bx,by',neg_sub]
  obtain ⟨x,hx⟩ := odd_zero g cg odd
  have eq : d x = (1-weight x) • (q-f origin) := sub_eq_zero.mp hx
  by_cases b : x ∈ A
  · have small : d x ∈ ball (0 : ℝ × ℝ) ε := by
      rw [mem_ball,dist_zero_right,eq,norm_smul_of_nonneg (sub_nonneg.mpr (w1 x))]
      rw [mem_ball,dist_eq_norm] at hq
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (w0 x))) hq
    exact (clear small ⟨x,b,rfl⟩).elim
  have a : weight x = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_ge b))
  have k : back x = origin := Subtype.ext (by simp [back,origin,a])
  change f x - f (back x) = _ at eq
  rw [k,a,sub_zero,one_smul] at eq
  exact ⟨x,sub_left_inj.mp eq⟩

end PlanarOpen

/-- A continuous planar injection on a neighborhood carries it onto a neighborhood. -/
theorem plane_interior {f : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : s ∈ 𝓝 p) (c : ContinuousOn f s) (inj : Set.InjOn f s) :
    f '' s ∈ 𝓝 (f p) := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let u (x : PlanarOpen.Disk) := p + r • x.val
  have cu : Continuous u := continuous_const.add (continuous_const_smul r |>.comp continuous_subtype_val)
  have m (x) : u x ∈ s := sub (by
    rw [mem_closedBall,dist_eq_norm,show u x = p + r • x.val from rfl,add_sub_cancel_left,
      norm_smul_of_nonneg pos.le]
    exact mul_le_of_le_one_right pos.le (PlanarOpen.bound x))
  have iu : Injective u := fun x y e => Subtype.ext
    (smul_right_injective _ pos.ne' (add_left_cancel (show p + r • x.val = p + r • y.val from e)))
  have t := PlanarOpen.center (f ∘ u) (c.comp_continuous cu m)
    (fun x y e => iu (inj (m x) (m y) e))
  rw [comp_apply,show u PlanarOpen.origin = p by simp [u,PlanarOpen.origin]] at t
  exact Filter.mem_of_superset t (by rintro _ ⟨x,rfl⟩; exact ⟨_,m x,rfl⟩)

open Filter

/-- An injective continuous change of planar coordinates preserves interior. -/
theorem plane_transfer {X : Type} [TopologicalSpace X] {z : X} {U : Set X} {j f : X → ℝ × ℝ}
    (ej : IsEmbedding j) (hu : j '' U ∈ 𝓝 (j z))
    (cf : Continuous f) (ij : InjOn f U) : f '' U ∈ 𝓝 (f z) := by
  let : Nonempty X := ⟨z⟩
  let g := f ∘ invFun j
  have hj (y) : g (j y) = f y := congrArg f (leftInverse_invFun ej.injective y)
  have cg : ContinuousOn g (j '' U) := by
    apply ej.isInducing.continuousOn_image_iff.mpr
    rw [show g ∘ j = f from funext hj]
    exact cf.continuousOn
  have ig : InjOn g (j '' U) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ k
    rw [hj,hj] at k
    exact congrArg j (ij ha hb k)
  have op := plane_interior hu cg ig
  rwa [hj,← image_comp,show g ∘ j = f from funext hj] at op

theorem plane_image {z : StandardDisk} {U : Set StandardDisk}
    (h : U ∈ 𝓝 z) (hz : ‖z.val‖ < 1) {f : StandardDisk → ℝ × ℝ}
    (cf : Continuous f) (ij : InjOn f U) : f '' U ∈ 𝓝 (f z) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let j : StandardDisk → ℝ × ℝ := e ∘ Subtype.val
  have ej : IsEmbedding j := e.isEmbedding.comp IsEmbedding.subtypeVal
  have hu : j '' U ∈ 𝓝 (j z) := by
    rw [show j = e ∘ Subtype.val from rfl,image_comp]
    apply e.isOpenMap.image_mem_nhds
    have h' : Subtype.val '' U ∈ map Subtype.val (𝓝 z) :=
      mem_map.mpr (mem_of_superset h (subset_preimage_image _ _))
    have m : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z.val :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball] using hz)) Metric.ball_subset_closedBall
    rwa [map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr m] at h'
  exact plane_transfer ej hu cf ij

end
end WeakSakuma
end
end

/-! ## DiskEdges -/
section

/-!
# Edge stars in a triangulated disk

Projecting a star with at most one extra vertex into a closed half-plane
would put its interior edge on the boundary line. Thus the edge has
at least two distinct opposite vertices.
-/
@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function Filter
open scoped Classical
noncomputable section
namespace DiskEdge

abbrev P := ℝ × ℝ

variable {V : Type} [Fintype V] {K : Tower.Complex V}
  (coord : StandardDisk ≃ₜ ↥K.points)

theorem no_half {x : ↥K.points} (hx : ‖(coord.symm x).val‖ < 1)
    {s : Set ↥K.points} (hs : s ∈ 𝓝 x) {f : ↥K.points → P}
    (c : Continuous f) (inj : InjOn f s) (zero : (f x).2 = 0)
    (nn : ∀ y ∈ s, 0 ≤ (f y).2) : False := by
  have near : coord ⁻¹' s ∈ 𝓝 (coord.symm x) :=
    coord.continuous.continuousAt.preimage_mem_nhds (by simpa using hs)
  have h := plane_image near hx (c.comp coord.continuous)
    (fun _ ha _ hb e => coord.injective (inj ha hb e))
  rw [image_comp,image_preimage_eq _ coord.surjective,comp_apply,coord.apply_symm_apply] at h
  have q : Ici (0:ℝ) ∈ 𝓝 (f x).2 := mem_of_superset (isOpenMap_snd.image_mem_nhds h) (by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact nn y hy)
  rw [← mem_interior_iff_mem_nhds,interior_Ici] at q
  exact zero.symm.not_lt q

def wings (K : Tower.Complex V) (i j : V) : Set V :=
  {k | k ≠ i ∧ k ≠ j ∧ ∃ y : ↥K.points, y.val i ≠ 0 ∧ y.val j ≠ 0 ∧ y.val k ≠ 0}

theorem coord_nhds (x : ↥K.points) (i : V) (h : x.val i ≠ 0) :
    ∀ᶠ y in 𝓝 x, y.val i ≠ 0 := by
  have c := (continuous_apply i).comp (continuous_subtype_val (p := fun t : V → ℝ => t ∈ K.points))
  exact c.continuousAt (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h)

theorem two_wings (x : ↥K.points) (hx : ‖(coord.symm x).val‖ < 1)
    (i j : V) (ij : i ≠ j) (h : ∀ k, x.val k ≠ 0 ↔ k = i ∨ k = j) :
    ∃ a ∈ wings K i j, ∃ b ∈ wings K i j, a ≠ b := by
  let s := {y : ↥K.points | y.val i ≠ 0 ∧ y.val j ≠ 0}
  have hs : s ∈ 𝓝 x := (coord_nhds x i ((h i).mpr (.inl rfl))).and
    (coord_nhds x j ((h j).mpr (.inr rfl)))
  by_contra no
  have one : ∃ a : V, ∀ b ∈ wings K i j, b = a := by
    by_cases m : (wings K i j).Nonempty
    · obtain ⟨a,ha⟩ := m
      exact ⟨a,fun b hb => by_contra fun ne => no ⟨b,hb,a,ha,ne⟩⟩
    exact ⟨i,fun b hb => (m ⟨b,hb⟩).elim⟩
  obtain ⟨a,ha⟩ := one
  let f := fun y : ↥K.points => (y.val i,1 - (y.val i + y.val j))
  have ci : Continuous fun y : ↥K.points => y.val i := (continuous_apply i).comp continuous_subtype_val
  have cj : Continuous fun y : ↥K.points => y.val j := (continuous_apply j).comp continuous_subtype_val
  have cf : Continuous f := ci.prodMk (continuous_const.sub (ci.add cj))
  have eq : x.val i + x.val j = 1 := by
    rw [← Fintype.sum_eq_add i j ij (fun k hk => by_contra fun hn =>
      ((h k).mp hn).elim hk.1 hk.2)]
    exact K.total _ x.property
  apply no_half coord hx hs cf _ (sub_eq_zero.mpr eq.symm)
  · intro y _
    apply sub_nonneg.mpr
    rw [← K.total _ y.property,← Finset.sum_pair ij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => K.nonneg _ y.property k)
  intro y hy z hz same
  have ei : y.val i = z.val i := congrArg Prod.fst same
  have ej : y.val j = z.val j := by
    have e : 1 - (y.val i + y.val j) = 1 - (z.val i + z.val j) := congrArg Prod.snd same
    linarith
  apply from_all_but_one y z a
  intro k ka
  by_cases ki : k = i
  · exact ki.symm ▸ ei
  by_cases kj : k = j
  · exact kj.symm ▸ ej
  have zero (u : ↥K.points) (hu : u ∈ s) : u.val k = 0 :=
    by_contra fun ne => ka (ha k ⟨ki,kj,u,hu.1,hu.2,ne⟩)
  exact (zero y hy).trans (zero z hz).symm

end DiskEdge
end
end WeakSakuma.Tower.Complex
end
end

/-! ## Coherent -/
section

/-!
# Coherent signs on triples of vertices

Only the signs, and not the sizes of the oriented areas, enter
the construction of the crossing tubes.
-/
@[expose] public section
namespace WeakSakuma.Position
open Tower
open scoped Classical
noncomputable section

structure Orientation (V : Type) where
  mag : V → V → V → ℝ
  swap : ∀ i j k, mag i k j = -mag i j k
  cycle : ∀ i j k, mag j k i = mag i j k

namespace Orientation
variable {V : Type} [Fintype V]
structure Coherent (u : Orientation V) (K : Tower.Complex V) : Prop where
  ne : ∀ {i j k : V}, i ≠ j → i ≠ k → j ≠ k → present K {i,j,k} → u.mag i j k ≠ 0
  adj : ∀ {i j k l : V}, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
    present K {i,j,k} → present K {i,j,l} → u.mag i j k * u.mag i j l < 0

end Orientation
end
end WeakSakuma.Position
end
end

/-! ## DiskIncidence -/
section

/-!
# Counting triangles at an interior edge of a disk

An interior edge has two opposite vertices by the half-plane test.
With the edge ordered, each pair of incident triangles has opposite
orientation signs, ruling out a third triangle.
-/
@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function DiskEdge
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (K : Tower.Complex V)

theorem disk_pair (coord : StandardDisk ≃ₜ ↥K.points)
    {u : Position.Orientation V} (coh : u.Coherent K)
    (z : StandardDisk) (hz : ‖z.val‖ < 1) (supp : Finset V)
    (hs : ∀ i, i ∈ supp ↔ (coord z).val i ≠ 0) (card : supp.card = 2) :
    {S : Finset V | S.card = 3 ∧ supp ⊆ S ∧ ∃ x ∈ K.points, ∀ i ∈ S, x i ≠ 0}.ncard = 2 := by
  obtain ⟨i,j,ij,e⟩ := Finset.card_eq_two.mp card
  have h (k) : (coord z).val k ≠ 0 ↔ k = i ∨ k = j := by simp [← hs,e]
  obtain ⟨a,ha,b,hb,ab⟩ := two_wings coord (coord z) (by simpa using hz) i j ij h
  have pres (k) (hk : k ∈ wings K i j) : Position.present K {i,j,k} := by
    obtain ⟨x,hi,hj,hk⟩ := hk.2.2
    exact ⟨_,x.property,by simp [hi,hj,hk]⟩
  have opp {k l : V} (hk : k ∈ wings K i j) (hl : l ∈ wings K i j) (ne : k ≠ l) :
      u.mag i j k * u.mag i j l < 0 :=
    coh.adj ij hk.1.symm hk.2.1.symm hl.1.symm hl.2.1.symm ne (pres k hk) (pres l hl)
  have only (k) (hk : k ∈ wings K i j) : k = a ∨ k = b := by
    by_contra! ne
    have pos := mul_pos_of_neg_of_neg (opp hk ha ne.1) (opp hk hb ne.2)
    rw [mul_mul_mul_comm] at pos
    exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (opp ha hb ab).le)
  have off (k) (hk : k ∈ wings K i j) : k ∉ supp := by simp [e,hk.1,hk.2.1]
  have face (k) (hk : k ∈ wings K i j) : (insert k supp).card = 3 ∧
      supp ⊆ insert k supp ∧ Position.present K (insert k supp) := by
    refine ⟨by rw [Finset.card_insert_of_notMem (off k hk),card],Finset.subset_insert _ _,?_⟩
    rw [e,Finset.insert_comm,Finset.pair_comm k j]
    exact pres k hk
  refine Set.ncard_eq_two.mpr ⟨insert a supp,insert b supp,?_,Set.ext fun S => ?_⟩
  · intro eq
    have m := Finset.mem_insert_self a supp
    rw [eq,Finset.mem_insert] at m
    exact (m.elim ab (off a ha))
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨c,sub,x,hx,p⟩
    obtain ⟨k,n,rfl⟩ := Finset.exists_eq_insert_iff.mpr ⟨sub,by rw [card,c]⟩
    have miss : k ≠ i ∧ k ≠ j := by simpa [e] using n
    rcases only k ⟨miss.1,miss.2,⟨x,hx⟩,p i (sub (by simp [e])),p j (sub (by simp [e])),
      p k (Finset.mem_insert_self _ _)⟩ with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  rintro (rfl|rfl)
  · exact face a ha
  exact face b hb

end
end WeakSakuma.Tower.Complex
end
end

/-! ## IncidentFaces -/
section

/-!
# All full facet pairs over an actual collision

At either source point, *every* incident triangle is movable.
The facet sets count the segments through a point, independently
of any choice of enumeration of triangles.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter Tower.Complex.DiskEdge
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V}

abbrev Coords (V : Type) := (V → ℝ) × (V → ℝ)
def stations (K : Tower.Complex V) (x : Coords V) : Set (Finset V × Finset V) :=
  facetsAt K x.1 ×ˢ facetsAt K x.2

theorem facets_single {x : V → ℝ} {S : Finset V} (s : S ∈ facetsAt K x)
    (card : (coeffs x).card = 3) : (facetsAt K x).ncard = 1 := by
  apply Set.ncard_eq_one.mpr
  have same (L) (h : L ∈ facetsAt K x) : coeffs x = L :=
    Finset.eq_of_subset_of_card_le h.2.1 (h.1.trans card.symm).le
  refine ⟨S,Set.ext fun L => ?_⟩
  exact ⟨fun h => (same L h).symm.trans (same S s),fun e => (mem_singleton_iff.mp e).symm ▸ s⟩

structure CollisionData (K : Tower.Complex V) (v : V → R3) (W : Set V)
    (B : Set (Coords V)) : Prop where
  generic : Generic W v
  near : ∀ x ∈ B, (stations K x).Nonempty
  valid : ∀ x ∈ B, ∀ P ∈ stations K x, admissible K W P.1 P.2 ∧
    x ∈ facePair K v P.1 P.2 ∧ facePair K v P.1 P.2 ⊆ B
  count : ∀ x ∈ B, ((coeffs x.1).card = 2 ∧ (coeffs x.2).card = 3 ∨
    (coeffs x.1).card = 3 ∧ (coeffs x.2).card = 2) → (stations K x).ncard = 2
  swap : ∀ x ∈ B, x.swap ∈ B

variable [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U} {M : Mesh q D}

omit [T2Space X] in
/-- If no triangle contains an interior support, each nearby support
is a singleton. An edge support would already lie on two triangles. -/
private theorem Mesh.coface (M : Mesh q D) (z : StandardDisk) (hz : ‖z.val‖ < M.b)
    (pair : ∀ u, ‖u.val‖ < M.b → (coeffs (M.coord u).val).card = 2 →
      (facetsAt M.K (M.coord u).val).ncard = 2) :
    (facetsAt M.K (M.coord z).val).Nonempty := by
  let x := M.coord z
  let s := {y : ↥M.K.points | ‖(M.coord.symm y).val‖ < M.b ∧ coeffs x.val ⊆ coeffs y.val}
  have hx : ‖(M.coord.symm x).val‖ < M.b := by simpa [x]
  have nh : s ∈ 𝓝 x := by
    have inside : ∀ᶠ y in 𝓝 x, ‖(M.coord.symm y).val‖ < M.b :=
      M.coord.symm.continuous.subtype_val.norm.continuousAt (gt_mem_nhds hx)
    refine inside.and ?_
    change ∀ᶠ y in 𝓝 x, ∀ ⦃i⦄, i ∈ coeffs x.val → i ∈ coeffs y.val
    simp only [coeffs_mem]
    apply eventually_all.mpr
    exact fun i => eventually_all.mpr fun hi => coord_nhds x i hi
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((M.K.total _ x.property).trans_ne one_ne_zero)
  by_contra no
  have off (y) (hy : y ∈ s) (j) (ji : j ≠ i) : y.val j = 0 := by
    by_contra hj
    have low : 1 < (coeffs y.val).card :=
      Finset.one_lt_card.mpr ⟨j,coeffs_mem.mpr hj,i,hy.2 (coeffs_mem.mpr hi),ji⟩
    have high : (coeffs y.val).card ≤ 3 := by
      rw [← Set.ncard_coe_finset,show (↑(coeffs y.val) : Set M.V) = {k | y.val k ≠ 0}
        from Set.ext fun _ => coeffs_mem]
      exact M.dim _ y.property
    by_cases three : (coeffs y.val).card = 3
    · exact no ⟨_,three,hy.2,_,y.property,fun _ h => coeffs_mem.mp h⟩
    have n := pair _ hy.1
    rw [M.coord.apply_symm_apply] at n
    obtain ⟨S,hS⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (facetsAt M.K y.val).ncard by
      rw [n (le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne high three)) low)]; decide)
    exact no ⟨S,hS.1,hy.2.trans hS.2.1,hS.2.2⟩
  apply no_half M.coord (hx.trans (M.lt.trans M.small)) nh
    (f := fun _ => (0,0)) continuous_const _ rfl (fun _ _ => le_rfl)
  exact fun y hy u hu _ => Tower.Complex.from_all_but_one y u i fun j ji => (off y hy j ji).trans (off u hu j ji).symm

theorem Mesh.collision_data {u : Orientation M.V} (coh : u.Coherent M.K) (protect : M.Protected E) (loc : IsLocallyInjective q)
    {v : M.V → R3} (gen : Generic M.W v)
    (linear : ∀ z, q (E.shadow z) = affine v (M.coord z)) :
    CollisionData M.K v M.W (doubleCoords M.coord E.shadow) := by
  have small {z w} (ne : z ≠ w) (eq : E.shadow z = E.shadow w) :
      ‖z.val‖ < M.b := lt_of_not_ge (fun h => ne (protect z w h eq))
  have card (z) (hz : ‖z.val‖ < M.b) (n : (coeffs (M.coord z).val).card = 2) :
      (facetsAt M.K (M.coord z).val).ncard = 2 :=
    M.K.disk_pair M.coord coh z (hz.trans (M.lt.trans M.small)) _ (fun _ => coeffs_mem) n
  have coface := fun z h => M.coface z h card
  constructor
  · exact gen
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩
    exact (coface z (small ne eq)).prod (coface w (small ne.symm eq.symm))
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩ ⟨S,T⟩ ⟨hs,ht⟩
    have sz : (M.coord z).val ∈ M.K.core S :=
      core_of_coeffs (M.coord z).property hs.2.1
    have tw : (M.coord w).val ∈ M.K.core T :=
      core_of_coeffs (M.coord w).property ht.2.1
    have hit : pairCoords M.coord (z,w) ∈ facePair M.K v S T :=
      ⟨sz,tw,(linear z).symm.trans ((congrArg q eq).trans (linear w))⟩
    obtain ⟨dis,whole⟩ := whole_pair M.coord v E.continuous E.locally loc linear hs.2.2 ht.2.2 ne eq hit
    exact ⟨⟨hs.2.2,ht.2.2,M.movable z (small ne eq) hs,
        M.movable w (small ne.symm eq.symm) ht,dis⟩,hit,whole⟩
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩ h
    have sz := small ne eq
    have tw := small ne.symm eq.symm
    change ((facetsAt M.K (M.coord z).val) ×ˢ (facetsAt M.K (M.coord w).val)).ncard = 2
    rw [Set.ncard_prod]
    rcases h with ⟨hz,hw⟩|⟨hz,hw⟩
    · rw [card z sz hz,facets_single (coface w tw).choose_spec hw,mul_one]
    · rw [card w tw hw,facets_single (coface z sz).choose_spec hz,one_mul]
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩
    exact ⟨(w,z),⟨ne.symm,eq.symm⟩,rfl⟩

end
end WeakSakuma.Position
end
end

/-! ## TriplePair -/
section

/-!
# A coordinate separating points of a triangle pair

Fix the coefficient of one vertex of the first triangle. The remaining
motion in that triangle is parallel to the opposite edge. A determinant
test makes that edge direction transverse to the second triangle, so
the remaining motion must vanish.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V}

omit [Fintype V] in
theorem three_at [DecidableEq V] (hc : S.card = 3) {i : V} (hi : i ∈ S) :
    ∃ j k, j ≠ i ∧ j ≠ k ∧ i ≠ k ∧ S = {j,i,k} := by
  obtain ⟨j,k,jk,eq⟩ := Finset.card_eq_two.mp
    (show (S.erase i).card = 2 by rw [Finset.card_erase_of_mem hi,hc])
  have ne : i ∉ ({j,k} : Finset V) := eq ▸ Finset.notMem_erase _ _
  simp at ne
  exact ⟨j,k,Ne.symm ne.1,jk,ne.2,by
    rw [Finset.insert_comm,← eq,Finset.insert_erase hi]⟩

theorem combine_sub (v : V → R3) (x y : V → ℝ) :
    combine v (x-y) = combine v x - combine v y := by
  simp [combine,sub_smul,Finset.sum_sub_distrib]

/-- Translate a dependence to any base vertex and omit its zero term. -/
theorem combine_base [DecidableEq V] {x : V → ℝ} {a : V}
    (sum : ∑ i, x i = 0) (off : supported (insert a S) x) (v : V → R3) :
    combine v x = ∑ i ∈ S, x i • (v i - v a) := by
  have rest (i : V) (_ : i ∈ Finset.univ) (h : i ∉ S) : x i • (v i - v a) = 0 := by
    by_cases e : i = a
    · rw [e,sub_self,smul_zero]
    rw [off i (by simp [e,h]),zero_smul]
  rw [Finset.sum_subset (Finset.subset_univ S) rest]
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum,zero_smul,sub_zero,combine]

theorem mass_ext [DecidableEq V] {p q : V → ℝ} {a : V}
    (sum : ∑ i, (p - q) i = 0) (off : supported (insert a S) (p - q))
    (same : ∀ i ∈ S, p i = q i) : p = q := by
  have z (i : V) (h : i ≠ a) : (p-q) i = 0 := by
    by_cases hi : i ∈ S
    · exact sub_eq_zero.mpr (same i hi)
    exact off i (by simp [h,hi])
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun i _ => z i)] at sum
  exact sub_eq_zero.mp (funext fun i => (eq_or_ne i a).elim (fun e => e.symm ▸ sum) (z i))

theorem core_diff {p q : V → ℝ} (hp : p ∈ K.core S) (hq : q ∈ K.core S) :
    (∑ i, (q-p) i = 0) ∧ supported S (q-p) := by
  refine ⟨?_,fun i hi => sub_eq_zero.mpr ((hq.2 _ hi).trans (hp.2 _ hi).symm)⟩
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,K.total _ hq.1,K.total _ hp.1,sub_self]

theorem displacement [DecidableEq V] (v : V → R3) {i j k : V}
    (jk : j ≠ k) {p q : V → ℝ} (hp : p ∈ K.core {i,j,k}) (hq : q ∈ K.core {i,j,k}) :
    combine v q - combine v p = (q j - p j) • (v j - v i) + (q k - p k) • (v k - v i) := by
  obtain ⟨sum,off⟩ := core_diff hp hq
  rw [← combine_sub,combine_base sum off]
  simp [jk]

theorem Generic.edge_plane [DecidableEq V] (gen : Generic W v) {a b c i j : V}
    (ok : admissible K W S {a,b,c}) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    vol (v b - v a) (v c - v a) (v j - v i) ≠ 0 := by
  obtain ⟨_,_,ws,wt,dis⟩ := ok
  have far {l m : V} (hl : l ∈ S) (hm : m ∈ ({a,b,c} : Finset V)) :
      l ≠ m := fun e => Finset.disjoint_left.mp dis hl (e.symm ▸ hm)
  have fa : a ≠ b ∧ a ≠ c ∧ a ≠ j := ⟨ab,ac,(far hj (by simp)).symm⟩
  exact gen ⟨b,c,j,a,a,i,wt (by simp),wt (by simp),ws hj,bc,
    (far hj (by simp)).symm,(far hj (by simp)).symm,fa,fa,
    far hi (by simp),far hi (by simp),ij⟩

theorem pair_eq (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) {i : V} (hi : i ∈ S)
    {x y} (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (same : x.1 i = y.1 i) : x = y := by
  classical
  obtain ⟨j,k,ji,jk,ik,rfl⟩ := three_at hs hi
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp ht
  have det := gen.edge_plane (i := j) (j := k) ok (by simp) (by simp) jk ab ac bc
  obtain ⟨xs,xt,xe⟩ := hx
  obtain ⟨ys,yt,ye⟩ := hy
  have e := displacement v ik ys xs
  rw [same,sub_self,zero_smul,zero_add,xe,ye,displacement v bc yt xt] at e
  obtain ⟨sb,sc,sk⟩ := transverse_zero det (sub_eq_zero.mpr e).symm
  obtain ⟨ms,os⟩ := core_diff ys xs
  obtain ⟨mt,ot⟩ := core_diff yt xt
  apply Prod.ext (mass_ext ms os ?_) (mass_ext mt ot ?_)
  · simp [same,sub_eq_zero.mp sk]
  · simp [sub_eq_zero.mp sb,sub_eq_zero.mp sc]

end
end WeakSakuma.Position
end
end

/-! ## PairZeros -/
section

/-!
# Endpoints of a transverse triangle intersection

Two zeros would give an affine dependence of four vertices. A single
zero fixes a coordinate and hence the entire pair by transversality.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V} {x : (V → ℝ) × (V → ℝ)}

theorem admissible.flip (ok : admissible K W S T) : admissible K W T S := by
  obtain ⟨s,t,a,b,d⟩ := ok
  exact ⟨t,s,b,a,d.symm⟩

theorem flip_pair (hx : x ∈ facePair K v S T) : x.swap ∈ facePair K v T S :=
  ⟨hx.2.1,hx.1,hx.2.2.symm⟩

theorem left_zero (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    {i : V} (hi : i ∈ S) (zx : x.1 i = 0) :
    (∀ j ∈ S, j ≠ i → x.1 j ≠ 0) ∧ (∀ j ∈ T, x.2 j ≠ 0) := by
  classical
  obtain ⟨_,_,ws,wt,dis⟩ := ok
  have ns {a : V} (ha : a ∈ S) : a ∉ T := Finset.disjoint_left.mp dis ha
  have nt {a : V} (ha : a ∈ T) : a ∉ S := Finset.disjoint_left.mp dis.symm ha
  have mass : ∑ j, (x.1 - x.2) j = 0 := by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,K.total _ hx.1.1,K.total _ hx.2.1.1,sub_self]
  obtain ⟨k,_,pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((K.total _ hx.1.1).trans_ne one_ne_zero)
  have kS : k ∈ S := by_contra fun h => pos (hx.1.2 _ h)
  have diff : x.1 ≠ x.2 := fun e => pos ((congrFun e k).trans (hx.2.1.2 k (ns kS)))
  have unique (j : V) (hj : j ∈ S ∪ T) (ji : j ≠ i) (z : x.1 j = x.2 j) : False := by
    let F := ((S ∪ T).erase i).erase j
    have hF : F.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ji,hj⟩),
        Finset.card_erase_of_mem (Finset.mem_union_left _ hi),Finset.card_union_of_disjoint dis,hs,ht]
    have sub : (F : Set V) ⊆ W := by
      intro l hl
      exact (Finset.mem_union.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).elim
        (fun a => ws a) (fun b => wt b)
    have erase {L : Finset V} (off : supported L (x.1 - x.2)) {l : V} (zero : x.1 l = x.2 l) :
        supported (L.erase l) (x.1 - x.2) := by
      intro m hm
      rcases eq_or_ne m l with rfl|ne
      · exact sub_eq_zero.mpr zero
      exact off m (fun h => hm (Finset.mem_erase.mpr ⟨ne,h⟩))
    have all : supported (S ∪ T) (x.1 - x.2) := fun l out =>
      sub_eq_zero.mpr ((hx.1.2 _ (fun h => out (Finset.mem_union_left _ h))).trans
        (hx.2.1.2 _ (fun h => out (Finset.mem_union_right _ h))).symm)
    have off : supported F (x.1 - x.2) := erase (erase all (zx.trans (hx.2.1.2 _ (ns hi)).symm)) z
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := Finset.card_eq_four.mp hF
    rw [eq] at off sub
    have base := And.intro ab (And.intro ac ad)
    have det : vol (v b-v a) (v c-v a) (v d-v a) ≠ 0 :=
      gen ⟨b,c,d,a,a,a,sub (by simp),sub (by simp),sub (by simp),bc,bd,cd,base,base,base⟩
    have e := combine_base mass off v
    rw [combine_sub,hx.2.2,sub_self,Finset.sum_insert (by simp [bc,bd]),
      Finset.sum_pair cd,← add_assoc,← sub_neg_eq_add,← neg_smul] at e
    obtain ⟨b0,c0,d0⟩ := transverse_zero det e
    apply diff
    apply mass_ext mass off
    simp [sub_eq_zero.mp (show x.1 b - x.2 b = 0 from b0),
      sub_eq_zero.mp (show x.1 c - x.2 c = 0 from c0),
      sub_eq_zero.mp (show x.1 d - x.2 d = 0 from neg_eq_zero.mp d0)]
  exact ⟨fun j h n z => unique j (Finset.mem_union_left _ h) n (z.trans (hx.2.1.2 _ (ns h)).symm),
    fun j h z => unique j (Finset.mem_union_right _ h) (fun e => ns hi (e ▸ h))
      ((hx.1.2 _ (nt h)).trans z.symm)⟩

end
end WeakSakuma.Position
end
end

/-! ## FacetDegree -/
section

/-!
# Number of nonzero coordinates at a double point

At the end of a face pair one point belongs to an open edge and
the other to an open triangle. Away from all coordinate zeros the
supports determine both triangles.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V} {x : (V → ℝ) × (V → ℝ)}

private theorem coeffs_full_core {z : V → ℝ} (hz : z ∈ K.core S)
    (full : ∀ i ∈ S, z i ≠ 0) : coeffs z = S := by
  ext i
  rw [coeffs_mem]
  exact ⟨fun n => by_contra (fun out => n (hz.2 _ out)),full i⟩

private theorem coeffs_partial_core {z : V → ℝ} (hz : z ∈ K.core S)
    (hs : S.card = 3) (some : ∃ i ∈ S, z i = 0 ∧ ∀ j ∈ S, j ≠ i → z j ≠ 0) :
    (coeffs z).card = 2 := by
  obtain ⟨i,hi,zero,rest⟩ := some
  have eq : coeffs z = S.erase i := by
    ext j
    rw [coeffs_mem,Finset.mem_erase]
    exact ⟨fun n => ⟨fun e => n (e.symm ▸ zero),by_contra (fun out => n (hz.2 _ out))⟩,
      fun h => rest j h.2 h.1⟩
  rw [eq,Finset.card_erase_of_mem hi,hs]

theorem pair_full_support (hx : x ∈ facePair K v S T)
    (missing : ¬ ((∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0))) :
    coeffs x.1 = S ∧ coeffs x.2 = T :=
  ⟨coeffs_full_core hx.1 (fun i hi e => missing (.inl ⟨i,hi,e⟩)),
    coeffs_full_core hx.2.1 (fun i hi e => missing (.inr ⟨i,hi,e⟩))⟩

theorem pair_support_count (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (missing : (∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0)) :
    ((coeffs x.1).card = 2 ∧ (coeffs x.2).card = 3) ∨
    ((coeffs x.1).card = 3 ∧ (coeffs x.2).card = 2) := by
  rcases missing with ⟨i,hi,z⟩|⟨i,hi,z⟩
  · obtain ⟨l,r⟩ := left_zero gen ok hs ht hx hi z
    exact .inl ⟨coeffs_partial_core hx.1 hs ⟨i,hi,z,l⟩,by rw [coeffs_full_core hx.2.1 r,ht]⟩
  obtain ⟨r,l⟩ := left_zero gen ok.flip ht hs (flip_pair hx) hi z
  exact .inr ⟨by rw [coeffs_full_core hx.1 l,hs],coeffs_partial_core hx.2.1 ht ⟨i,hi,z,r⟩⟩

end
end WeakSakuma.Position
end
end

/-! ## PairDirection -/
section

/-! # Feasible motions of two intersecting triangles

There are six barycentric weights, two mass equations and three equations
for coincident images. The kernel supplies a nonzero simultaneous motion.
At a point with positive barycentric weights, both directions are feasible.
Choose the sign in the kernel itself, before extending by zero.
-/

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower Module Topology Filter
noncomputable section
variable {V : Type} [Fintype V] {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V} {x : (V → ℝ) × (V → ℝ)}

theorem motion_combine (v : V → R3) (x y : V → ℝ) (r : ℝ) :
    combine v (x + r • y) = combine v x + r • combine v y := by
  simpa only [one_smul] using mix_combine v 1 r x y

theorem near_core {u z : V → ℝ} {U : Set ℝ} (pre : present K S) (hz : z ∈ K.core S)
    (sub : supported S u) (mass : ∑ i, u i = 0)
    (sign : ∀ i ∈ S, z i = 0 → ∀ t ∈ U, 0 ≤ t * u i) :
    ∀ᶠ t : ℝ in 𝓝[U] 0, z + t • u ∈ K.core S := by
  have ge : ∀ᶠ t : ℝ in 𝓝[U] 0, ∀ i, 0 ≤ z i + t * u i := by
    apply eventually_all.mpr
    intro i
    by_cases h : z i = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h,zero_add]
      by_cases hi : i ∈ S
      · exact sign i hi h t ht
      simp [sub i hi]
    have c : Continuous (fun t : ℝ => z i + t * u i) := by fun_prop
    have p := lt_of_le_of_ne (K.nonneg _ hz.1 i) (Ne.symm h)
    exact (c.continuousWithinAt.eventually (lt_mem_nhds (by simpa using p))).mono fun _ ht => ht.le
  obtain ⟨w,hw,full⟩ := pre
  apply ge.mono
  intro t ht
  have off : supported S (z + t • u) := fun i hi => by simp [hz.2 i hi,sub i hi]
  refine ⟨K.face _ hw _ ht ?_ (fun i hi => off i (fun mem => full i mem hi)),off⟩
  simp [Finset.sum_add_distrib,← Finset.mul_sum,mass,K.total z hz.1]

/-- If every coordinate except possibly i is positive, the ith one can
increase. Choose the sign of a kernel vector at i. Equality would force
the whole pair to be stationary by transversality. -/
theorem grow (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    {i : V} (hi : i ∈ S) (l : ∀ j ∈ S, j ≠ i → x.1 j ≠ 0) (r : ∀ j ∈ T, x.2 j ≠ 0) :
    ∃ y ∈ facePair K v S T, x.1 i < y.1 i := by
  classical
  let extend (A : Finset V) : (↥A → ℝ) →ₗ[ℝ] (V → ℝ) :=
    LinearMap.pi fun i => if h : i ∈ A then LinearMap.proj (⟨i,h⟩ : ↥A) else 0
  have sub (A : Finset V) (u : ↥A → ℝ) : supported A (extend A u) :=
    fun i hi => by simp [extend,hi]
  have retract (A : Finset V) (u : ↥A → ℝ) (zero : extend A u = 0) : u = 0 := by
    funext i
    simpa [extend,i.property] using congrFun zero i.val
  let M : ((↥S → ℝ) × (↥T → ℝ)) →ₗ[ℝ] R3 × ℝ × ℝ := {
    toFun := fun u => (combine v (extend S u.1) - combine v (extend T u.2),
      ∑ i, extend S u.1 i, ∑ i, extend T u.2 i)
    map_add' := by
      intro a b
      simp [combine,add_smul,Finset.sum_add_distrib,add_sub_add_comm]
    map_smul' := by
      intro a b
      simp [combine,mul_smul,Finset.smul_sum,Finset.mul_sum,smul_sub] }
  obtain ⟨d,hd,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) (by norm_num [finrank_prod,finrank_pi,R3,hs,ht]))
  obtain ⟨u,hu,nu,sg⟩ : ∃ u ∈ LinearMap.ker M, u ≠ 0 ∧ 0 ≤ u.1 ⟨i,hi⟩ := by
    rcases le_total 0 (d.1 ⟨i,hi⟩) with h|h
    · exact ⟨d,hd,ne,h⟩
    exact ⟨-d,(LinearMap.ker M).neg_mem hd,neg_ne_zero.mpr ne,neg_nonneg.mpr h⟩
  let w : (V → ℝ) × (V → ℝ) := (extend S u.1,extend T u.2)
  have nw : w ≠ 0 := fun e =>
    nu (Prod.ext (retract S _ (congrArg Prod.fst e)) (retract T _ (congrArg Prod.snd e)))
  have p : 0 ≤ w.1 i := by simpa [w,extend,hi] using sg
  have e := LinearMap.mem_ker.mp hu
  have a := near_core (U := Ioi 0) ok.1 hx.1 (sub S u.1) (congrArg (fun x => x.2.1) e)
    (fun j hj z t ht => mul_nonneg (le_of_lt ht)
      ((show i = j from Eq.symm (by_contra fun ne => l j hj ne z)) ▸ p))
  have b := near_core (U := Ioi 0) ok.2.1 hx.2.1 (sub T u.2) (congrArg (fun x => x.2.2) e)
    (fun j hj z => (r j hj z).elim)
  obtain ⟨t,pos,h₁,h₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (a.and b)).exists
  have mem : x + t • w ∈ facePair K v S T := by
    refine ⟨h₁,h₂,?_⟩
    have move : combine v w.1 = combine v w.2 := sub_eq_zero.mp (congrArg Prod.fst e)
    change combine v (x.1 + t • w.1) = combine v (x.2 + t • w.2)
    rw [motion_combine,motion_combine,hx.2.2,move]
  refine ⟨_,mem,lt_of_le_of_ne (le_add_of_nonneg_right (mul_nonneg pos.le p)) ?_⟩
  intro eq
  exact (smul_ne_zero pos.ne' nw) (add_eq_left.mp (pair_eq gen ok hs ht hi hx mem eq).symm)

end
end WeakSakuma.Position
end
end

/-! ## TriangleInterval -/
section

/-! # Nondegeneracy of a transverse triangle pair

An endpoint maximizes some coordinate, since the two masses agree.
That coordinate can increase whenever all the others are positive.
In particular, if one coordinate vanishes it can increase.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower Topology Filter
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3}
    {K : Tower.Complex V} {S T : Finset V} {x a b : (V → ℝ) × (V → ℝ)}

omit [Fintype V] in
private theorem coord {i : V} (m : x ∈ segment ℝ a b) :
    x.1 i ∈ uIcc (a.1 i) (b.1 i) := by
  obtain ⟨s,t,u,w,p,rfl⟩ := m
  rw [← segment_eq_uIcc]
  exact ⟨s,t,u,w,p,rfl⟩

theorem pair_endpoints (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (eq : facePair K v S T = segment ℝ a b) :
    (x = a ∨ x = b) ↔ (∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0) := by
  have ha : a ∈ facePair K v S T := by rw [eq]; exact left_mem_segment ..
  have hb : b ∈ facePair K v S T := by rw [eq]; exact right_mem_segment ..
  constructor
  · intro e
    by_contra! full
    obtain ⟨z,hz,e'⟩ : ∃ z ∈ facePair K v S T, facePair K v S T = segment ℝ x z :=
      e.elim (fun h => ⟨b,hb,by rw [h,eq]⟩) (fun h => ⟨a,ha,by rw [h,eq,segment_symm]⟩)
    obtain ⟨i,hi,le⟩ := Finset.exists_le_of_sum_le (f := z.1) (g := x.1)
      (Finset.card_pos.mp (show 0 < S.card by rw [hs]; decide))
      ((K.mass_one _ hz.1).trans (K.mass_one _ hx.1).symm).le
    obtain ⟨y,hy,gt⟩ := grow gen ok hs ht hx hi (fun j m _ => full.1 j m) full.2
    have w := coord (i := i) (show y ∈ segment ℝ x z by rwa [← e'])
    exact gt.not_ge (by rw [uIcc_of_ge le] at w; exact w.2)
  have zero_end {S T : Finset V} {x a b : (V → ℝ) × (V → ℝ)}
      (ok : admissible K W S T) (s : S.card = 3) (t : T.card = 3)
      (hx : x ∈ facePair K v S T) (ha : a ∈ facePair K v S T) (hb : b ∈ facePair K v S T)
      (m : x ∈ segment ℝ a b) (z : ∃ i ∈ S, x.1 i = 0) : x = a ∨ x = b := by
    obtain ⟨i,hi,zero⟩ := z
    rcases mem_uIcc.mp (coord (i := i) m) with h|h
    · exact .inl (pair_eq gen ok s t hi hx ha ((zero.trans_le (K.nonneg _ ha.1.1 i)).antisymm h.1))
    exact .inr (pair_eq gen ok s t hi hx hb ((zero.trans_le (K.nonneg _ hb.1.1 i)).antisymm h.1))
  have m : x ∈ segment ℝ a b := by rwa [← eq]
  rintro (z|z)
  · exact zero_end ok hs ht hx ha hb m z
  refine Or.imp (fun e => Prod.swap_injective e) (fun e => Prod.swap_injective e) ?_
  apply zero_end ok.flip ht hs (flip_pair hx) (flip_pair ha) (flip_pair hb) _ z
  obtain ⟨s,t,u,v,w,rfl⟩ := m
  exact ⟨s,t,u,v,w,rfl⟩

theorem pair_not_singleton (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (eq : facePair K v S T = segment ℝ a a) : False := by
  have ha : a ∈ facePair K v S T := by rw [eq]; exact left_mem_segment ..
  have all : ∀ x ∈ facePair K v S T, x = a := by simp [eq,segment_same]
  rcases (pair_endpoints gen ok hs ht ha eq).mp (.inl rfl) with ⟨i,hi,z⟩|⟨i,hi,z⟩
  · obtain ⟨l,r⟩ := left_zero gen ok hs ht ha hi z
    obtain ⟨y,hy,lt⟩ := grow gen ok hs ht ha hi l r
    exact lt.ne (congrArg (fun t => t.1 i) (all _ hy).symm)
  obtain ⟨l,r⟩ := left_zero gen ok.flip ht hs (flip_pair ha) hi z
  obtain ⟨y,hy,lt⟩ := grow gen ok.flip ht hs (flip_pair ha) hi l r
  exact lt.ne (congrArg (fun t => t.2 i) (all _ (flip_pair hy)).symm)

end
end WeakSakuma.Position
end
end

/-! ## CompactSegment -/
section

/-!
# Compact convex sets with an injective linear coordinate

The extrema determine the two endpoints, possibly equal. Interpolating
in the coordinate and using injectivity recovers every point of the set.
-/

@[expose] public section
namespace WeakSakuma.Position
open Set

theorem compact_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}
    (ne : B.Nonempty) (co : IsCompact B) (cv : Convex ℝ B)
    (L : E →L[ℝ] ℝ) (inj : Set.InjOn L B) :
    ∃ x y, B = segment ℝ x y := by
  obtain ⟨x,hx,lo⟩ := co.exists_isMinOn ne L.continuous.continuousOn
  obtain ⟨y,hy,hi⟩ := co.exists_isMaxOn ne L.continuous.continuousOn
  refine ⟨x,y,Set.Subset.antisymm ?_ (cv.segment_subset hx hy)⟩
  intro z hz
  have mem : L z ∈ segment ℝ (L x) (L y) := by
    rw [segment_eq_Icc (lo hy)]
    exact ⟨lo hz,hi hz⟩
  obtain ⟨u,v,hu,hv,total,eq⟩ := mem
  exact ⟨u,v,hu,hv,total,inj (cv hx hy hu hv total) hz (by rw [map_add,map_smul,map_smul,eq])⟩

end WeakSakuma.Position
end
end

/-! ## FaceSegments -/
section

/-!
# The segments through a point of the double locus

Only pairs of full triangles are indexed. In the interior of a segment
the two sets of positive coordinates recover its label uniquely.
At an endpoint their sizes are two and three in some order. Hence
exactly two labels occur there and both segments end there.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {B : Set (Coords V)}

def blocks (K : Tower.Complex V) (B : Set (Coords V)) : Set (Finset V × Finset V) :=
  {P | ∃ x ∈ B, P ∈ stations K x}

abbrev Pieces (K : Tower.Complex V) (B : Set (Coords V)) := ↥(blocks K B)

namespace CollisionData
variable (h : CollisionData K v W B)

theorem info (j : Pieces K B) (d : CollisionData K v W B) :
    admissible K W j.val.1 j.val.2 ∧ j.val.1.card = 3 ∧ j.val.2.card = 3 ∧
    (facePair K v j.val.1 j.val.2).Nonempty ∧ facePair K v j.val.1 j.val.2 ⊆ B := by
  obtain ⟨x,hx,p⟩ := j.property
  obtain ⟨ok,a,b⟩ := d.valid x hx _ p
  exact ⟨ok,p.1.1,p.2.1,⟨x,a⟩,b⟩

include h in
theorem station_iff (j : Pieces K B) (x : Coords V) (hx : x ∈ B) :
    j.val ∈ stations K x ↔ x ∈ facePair K v j.val.1 j.val.2 := by
  refine ⟨fun st => (h.valid x hx _ st).2.1,fun m => ?_⟩
  obtain ⟨ok,s,t,_⟩ := h.info j
  refine ⟨⟨s,?_,ok.1⟩,⟨t,?_,ok.2.1⟩⟩
  · intro i hi
    exact by_contra fun a => (coeffs_mem.mp hi) (m.1.2 _ a)
  · intro i hi
    exact by_contra fun a => (coeffs_mem.mp hi) (m.2.1.2 _ a)

include h in
theorem incident_count {x : Coords V} (hx : x ∈ B) :
    {j : Pieces K B | x ∈ facePair K v j.val.1 j.val.2}.ncard = (stations K x).ncard :=
  Set.ncard_congr (fun j _ => j.val)
    (fun j hj => (h.station_iff j x hx).mpr hj) (fun _ _ _ _ => Subtype.ext)
    (fun p hp => ⟨⟨p,x,hx,hp⟩,(h.valid x hx _ hp).2.1,rfl⟩)

theorem pieces_exist (d : CollisionData K v W B) :
    ∃ a b : Pieces K B → Coords V, ∀ j,
      facePair K v j.val.1 j.val.2 = segment ℝ (a j) (b j) := by
  have piece (j : Pieces K B) :
      ∃ x y, facePair K v j.val.1 j.val.2 = segment ℝ x y := by
    obtain ⟨ok,s,t,ne,_⟩ := d.info j
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < j.val.1.card by rw [s]; decide)
    let L : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact compact_segment ne (facePair_compact K v _ _) (facePair_convex v ok.1 ok.2.1)
      (L.comp (ContinuousLinearMap.fst ℝ _ _)) (fun _ hx _ hy eq => pair_eq d.generic ok s t hi hx hy eq)
  choose a b hab using piece
  exact ⟨a,b,hab⟩

end CollisionData

structure Decomposition (K : Tower.Complex V) (v : V → R3) (W : Set V) (B : Set (Coords V)) where
  data : CollisionData K v W B
  a : Pieces K B → Coords V
  b : Pieces K B → Coords V
  seg : ∀ j, facePair K v j.val.1 j.val.2 = segment ℝ (a j) (b j)

namespace Decomposition
variable (D : Decomposition K v W B)

theorem cover : B = ⋃ j, segment ℝ (D.a j) (D.b j) := by
  simp_rw [← D.seg]
  refine subset_antisymm ?_ (iUnion_subset fun j => (D.data.info j).2.2.2.2)
  intro x hx
  obtain ⟨p,hp⟩ := D.data.near x hx
  exact mem_iUnion.mpr ⟨⟨p,x,hx,hp⟩,(D.data.valid x hx p hp).2.1⟩

theorem ne (j) : D.a j ≠ D.b j := by
  obtain ⟨ok,s,t,_⟩ := D.data.info j
  exact fun e => pair_not_singleton D.data.generic ok s t ((D.seg j).trans (by rw [e]))

theorem meet (i j) (diff : i ≠ j) (x) (hi : x ∈ segment ℝ (D.a i) (D.b i))
    (hj : x ∈ segment ℝ (D.a j) (D.b j)) : x = D.a i ∨ x = D.b i := by
  rw [← D.seg] at hi hj
  obtain ⟨ok,s,t,_,sub⟩ := D.data.info i
  apply (pair_endpoints D.data.generic ok s t hi (D.seg i)).mpr
  by_contra h
  obtain ⟨a,b⟩ := pair_full_support hi h
  obtain ⟨p,q⟩ := (D.data.station_iff j _ (sub hi)).mpr hj
  apply diff
  apply Subtype.ext
  exact Prod.ext (Finset.eq_of_subset_of_card_le (a ▸ p.2.1) (p.1.trans s.symm).le)
    (Finset.eq_of_subset_of_card_le (b ▸ q.2.1) (q.1.trans t.symm).le)

theorem neighbor (i) (x : Coords V) (edge : x = D.a i ∨ x = D.b i) :
    ∃ j, j ≠ i ∧ (x = D.a j ∨ x = D.b j) ∧
      ∀ k, x = D.a k ∨ x = D.b k → k = i ∨ k = j := by
  have incl (j) (h : x = D.a j ∨ x = D.b j) : x ∈ segment ℝ (D.a j) (D.b j) :=
    h.elim (fun eq => eq.symm ▸ left_mem_segment ..) (fun eq => eq.symm ▸ right_mem_segment ..)
  have m := incl i edge
  rw [← D.seg] at m
  obtain ⟨ok,s,t,_,sub⟩ := D.data.info i
  have miss := (pair_endpoints D.data.generic ok s t m (D.seg i)).mp edge
  have count := D.data.count x (sub m) (pair_support_count D.data.generic ok s t m miss)
  let S := {j : Pieces K B | x ∈ facePair K v j.val.1 j.val.2}
  have n : S.ncard = 2 := (D.data.incident_count (sub m)).trans count
  have one : (S \ {i}).ncard = 1 := by rw [ncard_sdiff_singleton_of_mem (show i ∈ S from m),n]
  obtain ⟨j,eq⟩ := Set.ncard_eq_one.mp one
  have h : j ∈ S \ {i} := eq.symm ▸ mem_singleton _
  refine ⟨j,h.2,D.meet j i h.2 x ((D.seg j) ▸ h.1) (incl _ edge),fun k e => ?_⟩
  exact or_iff_not_imp_left.mpr fun ne =>
    (Set.ext_iff.mp eq k).mp ⟨show x ∈ facePair K v k.val.1 k.val.2 by rw [D.seg]; exact incl k e,ne⟩

end Decomposition
end
end WeakSakuma.Position
end
end

/-! ## CrossAlgebra -/
section

/-!
# Orientation of a crossing segment

If a nonzero displacement in the plane of u and v lies in the second
plane, the ordered scalar triple product of the two normals and the
displacement has a sign determined by the coefficient of v and the
oriented edge u. The length factor below uses the Euclidean sum of
squares, independently of the choice of norm for the topology.
-/
@[expose] public section
namespace WeakSakuma.Position
open Matrix
noncomputable section

def cross3 (u v : R3) : R3 :=
  (u.2.1*v.2.2 - u.2.2*v.2.1, u.2.2*v.1 - u.1*v.2.2, u.1*v.2.1 - u.2.1*v.1)

theorem axes_cross (x y : R3) : axes (cross3 x y) = axes x ⨯₃ axes y := rfl

def dot (u v : R3) : ℝ := axes u ⬝ᵥ axes v

theorem dot_pos {u : R3} (ne : u ≠ 0) : 0 < dot u u := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp
    (show axes u ≠ 0 from fun e => ne (axes_injective (e.trans (map_zero axes).symm)))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (axes u j))
    ⟨i,Finset.mem_univ i,mul_self_pos.mpr h⟩

theorem dot_combo (n x y : R3) (a b : ℝ) :
    dot n (a • x + b • y) = a * dot n x + b * dot n y := by
  simp only [dot,map_add,map_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem weighted_dot (s : ℝ) (x y z : R3) : dot (s • cross3 x y) z = s * vol x y z := by
  rw [vol_cycle,vol_cycle y z x,vol_axes,dot,map_smul,smul_dotProduct,axes_cross,dotProduct_comm]
  rfl

theorem plane_pairing (a b c : R3) (r s t : ℝ) :
    dot (r • cross3 a b) (s • a + t • c) = r * t * vol a b c := by
  have zero : vol a b a = 0 := by rw [vol_cycle,vol_repeat]
  rw [dot_combo,weighted_dot,weighted_dot,zero,mul_zero,mul_zero,zero_add,mul_left_comm t r,mul_assoc]

theorem cross3_swap (u v : R3) : cross3 v u = -cross3 u v := by
  apply axes_injective
  rw [map_neg,axes_cross,axes_cross,cross_anticomm]

theorem cross3_cycle (a b c : R3) : cross3 (c-b) (a-b) = cross3 (b-a) (c-a) := by
  apply axes_injective
  rw [axes_cross,axes_cross,← neg_sub b a,map_neg,← sub_sub_sub_cancel_right c b a,
    map_sub,map_sub,LinearMap.sub_apply,map_neg,map_neg,cross_self,neg_zero,sub_zero,cross_anticomm]

/-- In the product of the two frames, orthogonality leaves just one
nonzero term of the determinant. -/
theorem det_dot {D A B m n : R3} (md : dot m D = 0) (nd : dot n D = 0)
    (ma : dot m A = 0) :
    vol D A B * vol m n D = dot m B * -(dot n A * dot D D) := by
  let M (x y z : R3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![axes x,axes y,axes z]
  have det (x y z : R3) : (M x y z).det = vol x y z := by
    rw [vol_axes,triple_product_eq_det]
    rfl
  have product (i j : Fin 3) : (M m n D * (M D A B).transpose) i j =
      dot (![m,n,D] i) (![D,A,B] j) := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [mul_comm,← det,← det,← Matrix.det_transpose (M D A B),← Matrix.det_mul,
    Matrix.det_fin_three]
  simp [product,md,nd,ma]
  ring

/-- Contract the two cross products using the scalar quadruple product identity. -/
theorem cross3_motion (u v n : R3) (s r t : ℝ) {w : R3}
    (d : w = r • u + t • v) (flat : dot n w = 0) :
    t * vol (s • cross3 u v) n w = s * dot n u * dot w w := by
  have eq : r * dot n u + t * dot n v = 0 := by rw [← dot_combo,← d,flat]
  have norm : dot w w = r * dot w u + t * dot w v := by rw [← dot_combo,← d]
  rw [vol_axes,map_smul,axes_cross,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (axes u ⨯₃ axes v),cross_dot_cross,norm]
  unfold dot at *
  linear_combination -s * (axes w ⬝ᵥ axes u) * eq

end
end WeakSakuma.Position
end
end

/-! ## OrientedNormal -/
section

/-!
# The normal determined by an oriented source triangle

Weight the usual cross product by the orientation weight of the
parameter triangle. Both factors reverse sign under a transposition,
so the resulting vector depends only on the set of three vertices.
-/
@[expose] public section
namespace WeakSakuma.Position
open scoped Classical
noncomputable section
variable {V : Type} (u : Orientation V) (v : V → R3)

def weightedNormal (i j k : V) :=
  u.mag i j k • cross3 (v j - v i) (v k - v i)

private theorem weighted_swap (i j k : V) :
    weightedNormal u v i k j = weightedNormal u v i j k := by
  unfold weightedNormal
  rw [u.swap i j k,cross3_swap (v j - v i) (v k - v i),
    neg_smul,smul_neg,neg_neg]

private theorem weighted_cycle (i j k : V) :
    weightedNormal u v j k i = weightedNormal u v i j k := by
  unfold weightedNormal
  rw [u.cycle i j k,cross3_cycle (v i) (v j) (v k)]

private theorem weighted_eq (i j k a b c : V)
    (ha : a = i ∨ a = j ∨ a = k) (hb : b = i ∨ b = j ∨ b = k)
    (hc : c = i ∨ c = j ∨ c = k) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    weightedNormal u v a b c = weightedNormal u v i j k := by
  have s := weighted_swap u v i j k
  have t := weighted_cycle u v i j k
  have w := (weighted_cycle u v j k i).trans t
  have z := (weighted_swap u v j k i).trans t
  have h := (weighted_swap u v k i j).trans w
  rcases ha with e|e|e <;> subst a <;>
    rcases hb with e|e|e <;> subst b <;>
    rcases hc with e|e|e <;> subst c <;>
    first | contradiction | rfl | assumption

def realizesNormal (S : Finset V) (n : R3) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → n = weightedNormal u v a b c

def normalAt (S : Finset V) : R3 :=
  if h : ∃ n, realizesNormal u v S n then h.choose else 0

theorem normalAt_eq [DecidableEq V] {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    normalAt u v {i,j,k} = u.mag i j k • cross3 (v j - v i) (v k - v i) := by
  have h : ∃ n, realizesNormal u v {i,j,k} n := by
    refine ⟨weightedNormal u v i j k,?_⟩
    intro a ha b hb c hc ab ac bc
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
    exact (weighted_eq u v i j k a b c ha hb hc ab ac bc).symm
  rw [normalAt,dif_pos h]
  exact h.choose_spec i (by simp) j (by simp) k (by simp) ij ik jk

end
end WeakSakuma.Position
end
end

/-! ## PairSign -/
section

/-!
# A scalar orientation for ordered intersection segments

Use the common position on the first sheet. Reversing the segment
or exchanging sheets negates the orientation.
-/
@[expose] public section
namespace WeakSakuma.Position
noncomputable section
variable {V : Type} [Fintype V] (u : Orientation V) (v : V → R3)
    (S T : Finset V) (x y : (V → ℝ) × (V → ℝ))

def pairSign :=
  vol (normalAt u v S) (normalAt u v T)
    (combine v y.1 - combine v x.1)

theorem pairSign_neg : pairSign u v S T y x = -pairSign u v S T x y := by
  unfold pairSign
  rw [vol_cycle,vol_cycle,vol_rev,vol_cycle]

theorem pairSign_swap (hx : combine v x.1 = combine v x.2) (hy : combine v y.1 = combine v y.2) :
    pairSign u v T S x.swap y.swap = -pairSign u v S T x y := by
  change vol (normalAt u v T) (normalAt u v S)
    (combine v y.2 - combine v x.2) = _
  rw [← hy,← hx,pairSign,vol_cycle,vol_cycle,vol_axes,← cross_anticomm,dotProduct_neg,← vol_axes,vol_cycle]

end
end WeakSakuma.Position
end
end

/-! ## SignIdentity -/
section

/-!
# The endpoint sign of an ordered double segment

The first triangle has an edge ij and a third vertex k. At a point
on that edge the sign of an outgoing transverse chord can be read
from the orientation weights, the direction of ij and the second triangle.
Only the positive weight of k and squared length of the chord vary
when changing the outgoing chord in this segment.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T : Finset V} {x y : (V → ℝ) × (V → ℝ)}

theorem normal_cancel (u : Orientation V) (v : V → R3) {A : V → ℝ}
    (s : S.card = 3) (sum : ∑ i, A i = 0) (off : ∀ i ∉ S, A i = 0) :
    dot (normalAt u v S) (combine v A) = 0 := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp s
  rw [combine_base sum off,Finset.sum_pair jk,normalAt_eq u v ij ik jk,
    plane_pairing,vol_repeat,mul_zero]

theorem normal_chord (u : Orientation V) (v : V → R3) {p q : V → ℝ}
    (s : S.card = 3) (hp : p ∈ K.core S) (hq : q ∈ K.core S) :
    dot (normalAt u v S) (combine v q - combine v p) = 0 := by
  rw [← combine_sub]
  exact normal_cancel u v s (core_diff hp hq).1 (core_diff hp hq).2

theorem normal_edge_ne {u : Orientation V} {v : V → R3}
    (inj : u.Coherent K) (gen : Generic W v) {a b c i j : V}
    (ok : admissible K W S {a,b,c}) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    dot (normalAt u v {a,b,c}) (v j - v i) ≠ 0 := by
  rw [normalAt_eq u v ab ac bc,weighted_dot]
  exact mul_ne_zero (inj.ne ab ac bc ok.2.1) (gen.edge_plane ok hi hj ij ab ac bc)

theorem pairSign_identity [DecidableEq V] (u : Orientation V) (v : V → R3)
    {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ht : T.card = 3) (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) :
    y.1 k * pairSign u v {i,j,k} T x y =
      u.mag i j k * dot (normalAt u v T) (v j - v i) *
        dot (combine v y.1 - combine v x.1) (combine v y.1 - combine v x.1) := by
  have d := displacement v jk hx.1 hy.1
  rw [xk,sub_zero] at d
  rw [pairSign,normalAt_eq u v ij ik jk]
  apply cross3_motion _ _ _ _ _ _ d
  rw [hx.2.2,hy.2.2]
  exact normal_chord u v ht hx.2.1 hy.2.1

theorem pair_motion_pos {v : V → R3} (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (hy : y ∈ facePair K v S T) (ne : x ≠ y) :
    0 < dot (combine v y.1 - combine v x.1) (combine v y.1 - combine v x.1) := by
  apply dot_pos
  intro z
  have eq := (sub_eq_zero.mp z).symm
  have mid : (x.1,y.2) ∈ facePair K v S T := ⟨hx.1,hy.2.1,eq.trans hy.2.2⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  exact ne ((pair_eq gen ok hs ht hi hx mid rfl).trans
    (Prod.swap_injective (pair_eq gen ok.flip ht hs hj (flip_pair mid) (flip_pair hy) rfl)))

end
end WeakSakuma.Position
end
end

/-! ## SignTurn -/
section

/-!
# The common edge at a double point

Both the transverse frame and the sign comparison use the same edge.
The two pieces differ on exactly one of the sheets.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T S' T' : Finset V} {x y z : (V → ℝ) × (V → ℝ)}
    {u : Orientation V} {v : V → R3}

/-- A change in the first triangle occurs across a common edge.
Both signs and transverse frames use this same labelling. -/
theorem shared_edge (gen : Generic W v)
    (ok : admissible K W S T) (hs : S.card = 3) (ht : T.card = 3)
    (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : S ≠ S')
    (hx : x ∈ facePair K v S T) (hx' : x ∈ facePair K v S' T') :
    T = T' ∧ ∃ i j k l, S = {i,j,k} ∧ S' = {i,j,l} ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l ∧ x.1 i ≠ 0 ∧ x.1 j ≠ 0 := by
  obtain ⟨k,hk,nk⟩ := Finset.not_subset.mp (fun sub =>
    diff (Finset.eq_of_subset_of_card_le sub (hs'.trans hs.symm).le))
  obtain ⟨left,right⟩ := left_zero gen ok hs ht hx hk (hx'.1.2 _ nk)
  have same : T = T' := Finset.eq_of_subset_of_card_le
    (fun i hi => by_contra fun n => right i hi (hx'.2.1.2 i n)) (ht'.trans ht.symm).le
  have sub : S.erase k ⊆ S' := by
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact by_contra fun h => left i mem ne (hx'.1.2 i h)
  have card : (S.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk,hs]
  obtain ⟨l,nl,el⟩ := Finset.exists_eq_insert_iff.mpr ⟨sub,by rw [card,hs']⟩
  obtain ⟨i,j,ij,er⟩ := Finset.card_eq_two.mp card
  have ek := Finset.insert_erase hk
  have kl : k ≠ l := fun h => nk (h.symm ▸ el ▸ Finset.mem_insert_self _ _)
  have support (a : V) (h : a ∈ S.erase k) : a ≠ k ∧ a ≠ l ∧ x.1 a ≠ 0 :=
    ⟨(Finset.mem_erase.mp h).1,fun e => nl (e ▸ h),
      left a (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1⟩
  rw [er] at ek el support
  rw [Finset.insert_comm,Finset.pair_comm] at ek el
  obtain ⟨ik,il,xi⟩ := support i (by simp)
  obtain ⟨jk,jl,xj⟩ := support j (by simp)
  exact ⟨same,i,j,k,l,ek.symm,el.symm,ij,ik,jk,il,jl,kl,xi,xj⟩

end
end WeakSakuma.Position
end
end

/-! ## Tangent -/
section
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V]

def Tangent (x A : V → ℝ) : Prop := (∑ i, A i) = 0 ∧ (∀ i, x i = 0 → A i = 0)

def Positive (u : Orientation V) (v : V → R3) (S : Finset V) (A : V → ℝ) : Prop :=
  0 < dot (normalAt u v S) (combine v A)

def Frame (u : Orientation V) (v : V → R3) (S T : Finset V) (x F : Coords V) : Prop :=
  Tangent x.1 F.1 ∧ Tangent x.2 F.2 ∧ Positive u v T F.1 ∧ Positive u v S F.2

end
end WeakSakuma.Position
end
end

/-! ## FrameMotion -/
section

/-!
# Transverse motion at the vertices of the double locus

Only the frames at the endpoints enter the clipped displacement.
The heights along a segment are then controlled by convexity.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)} {S T : Finset V}

theorem Tangent.motion {x A : V → ℝ} (h : Tangent x A) (p : present K S) (hx : x ∈ K.core S) :
    ∀ᶠ r : ℝ in 𝓝 0, x + r • A ∈ K.core S := by
  simpa only [nhdsWithin_univ] using near_core (U := univ) (u := A) p hx
    (fun i hi => h.2 i (hx.2 i hi)) h.1 (fun i _ hi _ _ => by simp [h.2 i hi])

theorem Positive.mix {A B : V → ℝ} (h : Positive u v S A) (g : Positive u v S B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1) : Positive u v S (a • A + b • B) := by
  unfold Positive at *
  rw [mix_combine,dot_combo]
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_add] at ab
    simpa [← e,ab] using g
  exact add_pos_of_pos_of_nonneg (mul_pos e h) (mul_nonneg hb g.le)

namespace Decomposition
variable (D : Decomposition K v W Z)

def Field (u : Orientation V) (G : Coords V → Coords V) : Prop :=
  ∀ x i, x = D.a i ∨ x = D.b i → Frame u v i.val.1 i.val.2 x (G x)

end Decomposition
end
end WeakSakuma.Position
end
end

/-! ## FlatDirection -/
section

/-!
# A transverse direction on the flat sheet

At the edge of the bent sheet the two outgoing chords both lie on the
flat sheet. Each annihilates its own triangle normal and pairs nontrivially
with the other normal by general position. Weighting each chord by the
latter pairing gives a sum whose two pairings are positive squares.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {x y z : (V → ℝ) × (V → ℝ)} {u : Orientation V} {v : V → R3}

private theorem flat_chord {i j k : V} (jk : j ≠ k)
    {T : Finset V} (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) :
    combine v (y.2 - x.2) = (y.1 j - x.1 j) • (v j - v i) + y.1 k • (v k - v i) := by
  rw [combine_sub,← hy.2.2,← hx.2.2,displacement v jk hx.1 hy.1,xk,sub_zero]

private theorem flat_ray {i j k l : V} {T : Finset V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ok : admissible K W {i,j,k} T) (ok' : admissible K W {i,j,l} T)
    (ht : T.card = 3) (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) (xy : x ≠ y) :
    Tangent x.2 (y.2 - x.2) ∧
      dot (normalAt u v {i,j,k}) (combine v (y.2 - x.2)) = 0 ∧
      dot (normalAt u v {i,j,l}) (combine v (y.2 - x.2)) ≠ 0 := by
  have hs : ({i,j,k} : Finset V).card = 3 := by simp [ij,ik,jk]
  have yk : y.1 k ≠ 0 := fun eq =>
    xy (pair_eq gen ok hs ht (i := k) (by simp) hx hy (xk.trans eq.symm))
  have flat := (left_zero gen ok hs ht hx (i := k) (by simp) xk).2
  have base : i ≠ j ∧ i ≠ l ∧ i ≠ k := ⟨ij,il,ik⟩
  have det : vol (v j - v i) (v l - v i) (v k - v i) ≠ 0 :=
    gen ⟨j,l,k,i,i,i,ok.2.2.1 (by simp),ok'.2.2.1 (by simp),ok.2.2.1 (by simp),
      jl,jk,kl.symm,base,base,base⟩
  have ray := core_diff hx.2.1 hy.2.1
  refine ⟨⟨ray.1,fun m hm => ray.2 m (fun h => flat _ h hm)⟩,?_,?_⟩
  · rw [normalAt_eq u v ij ik jk,flat_chord jk hx hy xk,plane_pairing]
    rw [vol_repeat,mul_zero]
  · rw [normalAt_eq u v ij il jl,flat_chord jk hx hy xk,plane_pairing]
    exact mul_ne_zero (mul_ne_zero (inj.ne ij il jl ok'.1) yk) det

theorem flat_direction {i j k l a b c : V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ok : admissible K W {i,j,k} {a,b,c}) (ok' : admissible K W {i,j,l} {a,b,c})
    (hx : x ∈ facePair K v {i,j,k} {a,b,c}) (hy : y ∈ facePair K v {i,j,k} {a,b,c})
    (hx' : x ∈ facePair K v {i,j,l} {a,b,c}) (hz : z ∈ facePair K v {i,j,l} {a,b,c})
    (xy : x ≠ y) (xz : x ≠ z) :
    ∃ A : V → ℝ, Tangent x.2 A ∧ Positive u v {i,j,k} A ∧ Positive u v {i,j,l} A := by
  have ht : ({a,b,c} : Finset V).card = 3 := by simp [ab,ac,bc]
  have xk := hx'.1.2 k (by simp [Ne.symm ik,Ne.symm jk,kl])
  have xl := hx.1.2 l (by simp [Ne.symm il,Ne.symm jl,Ne.symm kl])
  obtain ⟨ty,yk,yl⟩ := flat_ray inj gen ij ik jk il jl kl ok ok' ht hx hy xk xy
  obtain ⟨tz,zl,zk⟩ := flat_ray inj gen ij il jl ik jk kl.symm ok' ok ht hx' hz xl xz
  let r := dot (normalAt u v {i,j,l}) (combine v (y.2 - x.2))
  let s := dot (normalAt u v {i,j,k}) (combine v (z.2 - x.2))
  refine ⟨r • (y.2 - x.2) + s • (z.2 - x.2),⟨?_,?_⟩,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,ty.1,tz.1,mul_zero,add_zero]
  · intro m h
    simp only [Pi.add_apply,Pi.smul_apply,ty.2 m h,tz.2 m h,smul_zero,add_zero]
  · rw [Positive,mix_combine,dot_combo,yk,mul_zero,zero_add]
    exact mul_self_pos.mpr zk
  · rw [Positive,mix_combine,dot_combo,zl,mul_zero,add_zero]
    exact mul_self_pos.mpr yl

end
end WeakSakuma.Position
end
end

/-! ## VertexFrame -/
section

/-!
# A common transverse frame at a double-curve vertex

On the bent sheet, take the edge vector multiplied by its signed
pairing with the opposite normal. Its new pairing is a positive square.
The other sheet uses a direction in the common positive half-planes
of the two adjacent normals.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T S' T' : Finset V} {x y z : (V → ℝ) × (V → ℝ)}
    {u : Orientation V} {v : V → R3}

private theorem bent_direction {i j k a b c : V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ok : admissible K W {i,j,k} {a,b,c}) {p : V → ℝ} (hi : p i ≠ 0) (hj : p j ≠ 0) :
    ∃ A : V → ℝ, Tangent p A ∧ Positive u v {a,b,c} A := by
  let r := dot (normalAt u v {a,b,c}) (v j - v i)
  have rn : r ≠ 0 := normal_edge_ne inj gen ok (by simp) (by simp) ij ab ac bc
  let A : V → ℝ := fun n => (if n = j then r else 0) - (if n = i then r else 0)
  have tan : Tangent p A := by
    refine ⟨by simp [A,Finset.sum_sub_distrib],?_⟩
    intro n hn
    have ni : n ≠ i := fun e => hi (e ▸ hn)
    have nj : n ≠ j := fun e => hj (e ▸ hn)
    simp [A,ni,nj]
  have move : combine v A = r • (v j - v i) := by
    simp [A,combine,sub_smul,ite_smul,Finset.sum_sub_distrib,smul_sub]
  refine ⟨A,tan,?_⟩
  have scale (x y : R3) : dot x (r • y) = r * dot x y := by
    rw [dot,map_smul,dotProduct_smul]; rfl
  unfold Positive
  rw [move,scale]
  exact mul_self_pos.mpr rn

private theorem negative_product {s t a b A B d m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (areas : A * B < 0) (hd : d ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (left : a * s = A * d * m) (right : b * t = B * d * n) :
    s * t < 0 := by
  have neg : (a * b) * (s * t) < 0 := by
    calc
      _ = (a * s) * (b * t) := by ring
      _ = A * B * (d^2 * (m * n)) := by rw [left,right]; ring
      _ < 0 := mul_neg_of_neg_of_pos areas (mul_pos
        (sq_pos_of_ne_zero hd) (mul_pos hm hn))
  exact neg_of_mul_neg_right neg (mul_nonneg ha hb)

private theorem left_frame (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : S ≠ S')
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    (∃ F : Coords V, Frame u v S T x F ∧ Frame u v S' T' x F) ∧
      pairSign u v S T x y * pairSign u v S' T' x z < 0 := by
  obtain ⟨rfl,i,j,k,l,rfl,rfl,ij,ik,jk,il,jl,kl,xi,xj⟩ :=
    shared_edge gen ok hs ht hs' ht' diff hx hx'
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp ht
  obtain ⟨A,ta,pa⟩ := bent_direction inj gen ij ab ac bc ok xi xj
  obtain ⟨B,tb,pb,pb'⟩ := flat_direction inj gen ij ik jk il jl kl ab ac bc ok ok'
    hx hy hx' hz xy xz
  refine ⟨⟨(A,B),⟨ta,tb,pa,pb⟩,⟨ta,tb,pa,pb'⟩⟩,?_⟩
  have xk := hx'.1.2 k (by simp [Ne.symm ik,Ne.symm jk,kl])
  have xl := hx.1.2 l (by simp [Ne.symm il,Ne.symm jl,Ne.symm kl])
  exact negative_product (K.nonneg _ hy.1.1 k) (K.nonneg _ hz.1.1 l)
    (inj.adj ij ik jk il jl kl ok.1 ok'.1)
    (normal_edge_ne inj gen (i := i) (j := j) ok (by simp) (by simp) ij ab ac bc)
    (pair_motion_pos gen ok hs ht hx hy xy)
    (pair_motion_pos gen ok' hs' ht hx' hz xz)
    (pairSign_identity u v ij ik jk ht hx hy xk)
    (pairSign_identity u v ij il jl ht hx' hz xl)

theorem vertex_frame (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : (S,T) ≠ (S',T'))
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    (∃ F : Coords V, Frame u v S T x F ∧ Frame u v S' T' x F) ∧
      pairSign u v S T x y * pairSign u v S' T' x z < 0 := by
  by_cases l : S = S'
  · have r : T ≠ T' := fun e => diff (Prod.ext l e)
    obtain ⟨⟨F,a,b⟩,h⟩ := left_frame inj gen ok.flip ok'.flip ht hs ht' hs' r (flip_pair hx) (flip_pair hy)
      (flip_pair hx') (flip_pair hz) (fun e => xy (Prod.swap_injective e))
      (fun e => xz (Prod.swap_injective e))
    rw [pairSign_swap _ _ _ _ _ _ hx.2.2 hy.2.2,pairSign_swap _ _ _ _ _ _ hx'.2.2 hz.2.2,
      neg_mul_neg] at h
    exact ⟨⟨F.swap,⟨a.2.1,a.1,a.2.2.2,a.2.2.1⟩,⟨b.2.1,b.1,b.2.2.2,b.2.2.1⟩⟩,h⟩
  exact left_frame inj gen ok ok' hs ht hs' ht' l hx hy hx' hz xy xz

end
end WeakSakuma.Position
end
end

/-! ## PhaseEdges -/
section

/-! # Angle increments of disjoint paths -/
@[expose] public section
namespace WeakSakuma.PhaseEdges
open Set Function Topology
noncomputable section

def inc (g : I → T) : ℝ := by
  classical
  exact if h : Continuous g then (real_lift g h).choose 1 - (real_lift g h).choose 0 else (0:ℝ)

theorem inc_of_lift {g : I → T} {a : I → ℝ} (ca : Continuous a)
    (eq : ∀ x, modOne (a x) = g x) : inc g = a 1 - a 0 := by
  have cg : Continuous g := (show modOne ∘ a = g from funext eq) ▸ modOne_cont.comp ca
  rw [inc,dif_pos cg]
  exact circle_lift_delta (real_lift g cg).choose_spec.1 ca
    (fun x => ((real_lift g cg).choose_spec.2 x).trans (eq x).symm)

theorem inc_mod {g : I → T} (cg : Continuous g) : modOne (inc g) = g 1 - g 0 := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  rw [inc_of_lift c e,show modOne (a 1 - a 0) = modOne (a 1) - modOne (a 0) from
    AddCircle.coe_sub _ _ _,e,e]

theorem inc_shift {g : I → T} (cg : Continuous g) (d : T) :
    inc (fun t => g t + d) = inc g := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective d
  have eq (t) : modOne (a t + r) = g t + d := by rw [modOne_add,e,show modOne r = d from hr]
  rw [inc_of_lift (c.add continuous_const) eq,inc_of_lift c e]
  simp only [Pi.add_apply]
  ring

theorem inc_rev {g : I → T} (cg : Continuous g) :
    inc (g ∘ unitInterval.symm) = -inc g := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  rw [inc_of_lift (g := g ∘ unitInterval.symm) (c.comp unitInterval.continuous_symm) (fun t => e _),inc_of_lift c e]
  simp

theorem inc_rect {g : I × I → T} (cg : Continuous g) :
    inc (fun t => g (t,0)) + inc (fun t => g (1,t)) =
      inc (fun t => g (0,t)) + inc (fun t => g (t,1)) := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  have hor (x : I) : inc (fun t => g (t,x)) = a (1,x) - a (0,x) :=
    inc_of_lift (c.comp (continuous_id.prodMk continuous_const)) (fun t => e (t,x))
  have ver (x : I) : inc (fun t => g (x,t)) = a (x,1) - a (x,0) :=
    inc_of_lift (c.comp (continuous_const.prodMk continuous_id)) (fun t => e (x,t))
  rw [hor,ver,ver,hor]
  ring

/-- Opposite sides of the homotopy square agree, so the two loops
have the same real increment. -/
theorem circle_lift_transport (H : I × I → AddCircle (1 : ℝ)) (c : Continuous H)
    (e : ∀ s, H (s,1) = H (s,0)) {a : I → ℝ} {n : ℤ} (ca : Continuous a)
    (ha : ∀ t, (a t : AddCircle (1 : ℝ)) = H (0,t)) (ea : a 1 = a 0 + n) :
    ∃ b : I → ℝ, Continuous b ∧ (∀ t, (b t : AddCircle (1 : ℝ)) = H (1,t)) ∧
      b 1 = b 0 + n := by
  obtain ⟨b,cb,hb⟩ := real_lift (fun t => H (1,t))
    (c.comp (continuous_const.prodMk continuous_id))
  have h := inc_rect c
  rw [funext e,add_comm (inc (fun t => H (0,t)))] at h
  have d := add_left_cancel h
  rw [inc_of_lift cb hb,inc_of_lift ca ha,ea,add_sub_cancel_left] at d
  exact ⟨b,cb,hb,sub_eq_iff_eq_add'.mp d⟩

def unit (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z,by
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

def arg (z : ℂ) : T := if h : z ≠ 0 then angleMap.symm (unit z h) else 0

theorem arg_cont {X : Type} [TopologicalSpace X] {f : X → ℂ}
    (c : Continuous f) (ne : ∀ x, f x ≠ 0) : Continuous fun x => arg (f x) := by
  simp only [arg,dif_pos (ne _)]
  exact angleMap.symm.continuous.comp
    (((c.norm.inv₀ fun x => norm_ne_zero_iff.mpr (ne x)).smul c).subtype_mk _)

def turn : T := angleMap.symm (unit (-1) (by norm_num))

theorem turn_ne : turn ≠ 0 := by
  intro eq
  have h : (unit (-1) (by norm_num)) = angleMap 0 := (angleMap.apply_symm_apply _).symm.trans
    (congrArg angleMap eq)
  rw [angleMap,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero] at h
  have u := congrArg (fun x : Circle => (x : ℂ)) h
  norm_num [unit] at u

theorem arg_neg {z : ℂ} (hz : z ≠ 0) : arg (-z) = arg z + turn := by
  have neg : -z ≠ 0 := neg_ne_zero.mpr hz
  have add (x y : T) : angleMap (x+y) = angleMap x * angleMap y := by
    simp only [angleMap,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
  apply angleMap.injective
  simp only [arg,dif_pos hz,dif_pos neg,add,turn,angleMap.apply_symm_apply]
  apply Circle.ext
  change _ = ((unit z hz : Circle) : ℂ) * ((unit (-1) (by norm_num) : Circle) : ℂ)
  simp [unit]

end
end WeakSakuma.PhaseEdges
end
end

/-! ## DiskOrientation -/
section

/-!
# Coherent orientation without straight-line coordinates

For each ordered triple add the angle increments of its three edges
seen from the opposite vertices. The sum is a half-turn modulo one.
For adjacent triangles the sums cancel by two products of disjoint
edges and the triangles seen from the respective opposite vertices.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower PhaseEdges
noncomputable section

namespace OrientDisk
variable {V : Type} [DecidableEq V]

open Tower.Complex (vertex)

def line (x y : V → ℝ) (t : I) := (1-t.val) • x + t.val • y

omit [DecidableEq V] in
@[simp] theorem line_zero (x y : V → ℝ) : line x y 0 = x := by simp [line]
omit [DecidableEq V] in
@[simp] theorem line_one (x y : V → ℝ) : line x y 1 = y := by simp [line]

def edge (i j : V) := line (vertex i) (vertex j)

def view (f : (V → ℝ) → ℂ) (i j k : V) (t : I) :=
  arg (f (vertex i) - f (edge j k t))

def spin (f : (V → ℝ) → ℂ) (i j k : V) := inc (view f i j k)

def sign (f : (V → ℝ) → ℂ) (i j k : V) :=
  spin f i j k + spin f j k i + spin f k i j

theorem rev (f : (V → ℝ) → ℂ) (i j k : V) :
    spin f i k j = -spin f i j k := by
  have e : view f i k j = view f i j k ∘ unitInterval.symm := by
    funext t
    have p : edge k j t = edge j k (unitInterval.symm t) := by
      simp only [edge,line,unitInterval.coe_symm_eq,sub_sub_cancel,add_comm]
    simp only [comp_apply,view,p]
  rw [spin,spin,e]
  by_cases h : Continuous (view f i j k)
  · exact inc_rev h
  have h' : ¬ Continuous (view f i j k ∘ unitInterval.symm) := by
    intro c
    exact h (by simpa [Function.comp_def] using c.comp unitInterval.continuous_symm)
  simp only [inc,dif_neg h,dif_neg h',neg_zero]

theorem swap (f : (V → ℝ) → ℂ) (i j k : V) :
    sign f j i k = -sign f i j k := by
  rw [sign,sign,rev f j k i,rev f i j k,rev f k i j]
  ring

theorem rotate (f : (V → ℝ) → ℂ) (i j k : V) :
    sign f j k i = sign f i j k := by unfold sign;ring

variable [Fintype V] {K : Tower.Complex V} {f : (V → ℝ) → ℂ}
    (c : ContinuousOn f K.points) (inj : InjOn f K.points)
    {i j k l : V} {S R : Finset V}

omit [DecidableEq V] in
theorem line_mem (h : present K S) {x y} (a : x ∈ K.core S) (b : y ∈ K.core S) (t : I) :
    line x y t ∈ K.core S :=
  core_convex h a b (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)

theorem edge_mem (h : present K S) (a : i ∈ S) (b : j ∈ S) (t : I) :
    edge i j t ∈ K.core S := line_mem h (unit_core h a) (unit_core h b) t

omit [DecidableEq V] in
theorem sub_present (h : present K S) (s : R ⊆ S) : present K R := by
  obtain ⟨x,m,n⟩ := h
  exact ⟨x,m,fun i h => n i (s h)⟩

include inj in
theorem outside {x} (a : vertex i ∈ K.points) (b : x ∈ K.core S) (m : i ∉ S) :
    f (vertex i) - f x ≠ 0 := by
  intro e
  have h := congrFun (inj a b.1 (sub_eq_zero.mp e)) i
  simp [vertex,b.2 i m] at h

include c inj in
theorem look (p : present K S) (u : i ∈ S) (v : j ∈ S) (w : k ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) : Continuous (view f i j k) := by
  have h : present K {j,k} := sub_present p (R := {j,k}) (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
  apply arg_cont (continuous_const.sub
    (c.comp_continuous (show Continuous (edge j k) by unfold edge line;fun_prop)
      (fun t => (edge_mem h (by simp) (by simp) t).1)))
  exact fun t => outside inj (unit_core p u).1 (edge_mem h (by simp) (by simp) t)
    (by simp [ij,ik])

include c inj in
theorem nonzero (p : present K {i,j,k}) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    sign f i j k ≠ 0 := by
  have e (a b : V) (ha : a ∈ ({i,j,k} : Finset V)) (hb : b ∈ ({i,j,k} : Finset V)) (n : a ≠ b) :
      arg (f (vertex b) - f (vertex a)) = arg (f (vertex a) - f (vertex b)) + PhaseEdges.turn := by
    rw [← neg_sub (f (vertex a)),arg_neg]
    exact outside inj (unit_core p ha).1
      (unit_core (sub_present p (R := {b}) (by simp [hb])) (by simp)) (by simp [n])
  have h : modOne (sign f i j k) = PhaseEdges.turn := by
    rw [sign,modOne_add,modOne_add,spin,spin,spin,
      inc_mod (look c inj p (by simp) (by simp) (by simp) ij ik),
      inc_mod (look c inj p (by simp) (by simp) (by simp) jk ij.symm),
      inc_mod (look c inj p (by simp) (by simp) (by simp) ik.symm jk.symm)]
    simp only [view,edge,line_zero,line_one]
    rw [e i j (by simp) (by simp) ij,e i k (by simp) (by simp) ik,
      e j k (by simp) (by simp) jk]
    abel
  exact fun eq => turn_ne (h.symm.trans (by rw [eq,modOne_zero]))

include c inj in
theorem square (p : present K {i,k}) (q : present K {j,l})
    (ij : i ≠ j) (il : i ≠ l) (kj : k ≠ j) (kl : k ≠ l) :
    spin f j i k + spin f k j l = spin f i j l + spin f l i k := by
  have a t := edge_mem (i:=i) (j:=k) p (by simp) (by simp) t
  have b t := edge_mem (i:=j) (j:=l) q (by simp) (by simp) t
  have ne (s t) : f (edge i k s) - f (edge j l t) ≠ 0 := by
    intro h
    have z := inj (a s).1 (b t).1 (sub_eq_zero.mp h)
    have m := K.mass_one _ (a s)
    rw [z] at m
    have e : Tower.Complex.mass {i,k} (edge j l t) = 0 :=
      Finset.sum_eq_zero (fun x hx => (b t).2 x (by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [ij,il,kj,kl]))
    exact zero_ne_one (e.symm.trans m)
  let g := fun x : I × I => arg (f (edge i k x.1) - f (edge j l x.2))
  have ca := c.comp_continuous (show Continuous (edge i k) by unfold edge line;fun_prop)
    (fun t => (a t).1)
  have cb := c.comp_continuous (show Continuous (edge j l) by unfold edge line;fun_prop)
    (fun t => (b t).1)
  have cg : Continuous g := arg_cont ((ca.comp continuous_fst).sub
    (cb.comp continuous_snd)) (fun x => ne _ _)
  have back (t) : inc (fun s => g (s,t)) =
      inc (fun s => arg (f (edge j l t) - f (edge i k s))) := by
    have d (s) : arg (f (edge j l t) - f (edge i k s)) = g (s,t) + PhaseEdges.turn := by
      rw [← neg_sub,arg_neg (ne s t)]
    rw [funext d]
    exact (inc_shift (g := fun s => g (s,t)) (cg.comp (continuous_id.prodMk continuous_const)) PhaseEdges.turn).symm
  have h := inc_rect cg
  rw [back,back] at h
  simpa only [g,edge,line_zero,line_one,spin,view] using! h

include c inj in
theorem triangle (p : present K {i,j,k}) (q : vertex l ∈ K.points)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    spin f l i j + spin f l j k = spin f l i k := by
  let u := fun z : I × I => line (vertex i) (edge j k z.2) z.1
  have h (z) : u z ∈ K.core {i,j,k} :=
    line_mem p (unit_core p (by simp)) (edge_mem p (by simp) (by simp) _) _
  have g := arg_cont (continuous_const.sub
    (c.comp_continuous (show Continuous u by unfold u edge line;fun_prop)
    (fun t => (h t).1))) (fun t => outside inj q (h t) (by simp [li,lj,lk]))
  have e := inc_rect g
  have z : inc (fun _ => arg (f (vertex l) - f (vertex i))) = 0 := by
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (arg (f (vertex l) - f (vertex i)))
    rw [inc_of_lift (a := fun _ => r) continuous_const (fun _ => hr)]
    simp
  simpa only [comp_apply,Pi.sub_apply,u,edge,line_zero,line_one,z,zero_add,spin,view] using! e

include c inj in
theorem adjacent (p : present K {i,j,k}) (q : present K {i,j,l}) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    sign f i j k = -sign f i j l := by
  have ik' : present K {i,k} := sub_present p (by intro x; simp; tauto)
  have jk' : present K {j,k} := sub_present p (by intro x; simp; tauto)
  have il' : present K {i,l} := sub_present q (by intro x; simp; tauto)
  have jl' : present K {j,l} := sub_present q (by intro x; simp; tauto)
  have a := square c inj ik' jl' ij il jk.symm kl
  have b := square c inj il' jk' ij ik jl.symm kl.symm
  have u := triangle c inj p (unit_core q (i:=l) (by simp)).1 il.symm jl.symm kl.symm
  have v := triangle c inj q (unit_core p (i:=k) (by simp)).1 ik.symm jk.symm kl
  rw [sign,sign,rev f j i k,rev f j i l]
  linarith

end OrientDisk

/-- A triangulated topological disk has coherent triangle signs with respect
to any homeomorphism to the standard disk. -/
theorem disk_orientation {V : Type} [Fintype V] {K : Tower.Complex V}
    (e : StandardDisk ≃ₜ ↥K.points) : ∃ u : Orientation V, u.Coherent K := by
  classical
  let f (x : V → ℝ) := if h : x ∈ K.points then (e.symm ⟨x,h⟩).val else (0:ℂ)
  have val (x) (h : x ∈ K.points) : f x = (e.symm ⟨x,h⟩).val := dif_pos h
  have c : ContinuousOn f K.points := by
    apply continuousOn_iff_continuous_restrict.mpr
    rw [show K.points.domRestrict f = Subtype.val ∘ e.symm from funext fun x => val x x.property]
    exact e.symm.continuous.subtype_val
  have inj : InjOn f K.points := by
    intro x hx y hy eq
    rw [val x hx,val y hy] at eq
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext eq))
  have sw (i j k) : OrientDisk.sign f i k j = -OrientDisk.sign f i j k := by
    rw [OrientDisk.rotate f j i k,OrientDisk.swap]
  refine ⟨⟨OrientDisk.sign f,sw,OrientDisk.rotate f⟩,?_,?_⟩
  · intro i j k ij ik jk p
    exact OrientDisk.nonzero c inj p ij ik jk
  intro i j k l ij ik jk il jl kl p q
  change OrientDisk.sign f i j k * OrientDisk.sign f i j l < 0
  rw [OrientDisk.adjacent c inj p q ij ik jk il jl kl,neg_mul,← sq]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (OrientDisk.nonzero c inj q ij il jl))

end
end WeakSakuma.Position
end
end

/-! ## OrientedFaces -/
section

/-!
# Orientation at an edge of the actual disk

The chord of a segment and the two ordered triangle normals define
a scalar sign. It changes on exchanging the sheets. At a common end
of two segments the outgoing signs differ, since the two triangles
of the bent sheet induce opposite signs on their common edge.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {B : Set (Coords V)}

namespace Decomposition
variable (D : Decomposition K v W B)

def sign (_D : Decomposition K v W B) (u : Orientation V) (i : Pieces K B) := pairSign u v i.val.1 i.val.2

theorem left (i) : D.a i ∈ facePair K v i.val.1 i.val.2 := by
  rw [D.seg]
  exact left_mem_segment ..

theorem right (i) : D.b i ∈ facePair K v i.val.1 i.val.2 := by
  rw [D.seg]
  exact right_mem_segment ..

def other (i : Pieces K B) : Pieces K B := by
  refine ⟨i.val.swap,?_⟩
  obtain ⟨x,hx,a,b⟩ := i.property
  exact ⟨x.swap,D.data.swap x hx,b,a⟩

theorem ends_swap (i) (x) (ep : x = D.a i ∨ x = D.b i) :
    x.swap = D.a (D.other i) ∨ x.swap = D.b (D.other i) := by
  have m : x ∈ facePair K v i.val.1 i.val.2 := by
    rcases ep with rfl | rfl
    · exact D.left i
    · exact D.right i
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  have n := (pair_endpoints D.data.generic ok s t m (D.seg i)).mp ep
  exact (pair_endpoints D.data.generic ok.flip t s (flip_pair m) (D.seg (D.other i))).mpr n.symm

theorem pair_of_ends (i x y) (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i) :
    x ∈ facePair K v i.val.1 i.val.2 ∧ y ∈ facePair K v i.val.1 i.val.2 ∧ x ≠ y := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨D.left i,D.right i,D.ne i⟩
  · exact ⟨D.right i,D.left i,(D.ne i).symm⟩

variable {u : Orientation V}

theorem adjacent (inj : u.Coherent K) (i j) (diff : i ≠ j) (x y z)
    (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (f : x = D.a j ∧ z = D.b j ∨ x = D.b j ∧ z = D.a j) :
    (∃ F, Frame u v i.val.1 i.val.2 x F ∧ Frame u v j.val.1 j.val.2 x F) ∧
      D.sign u i x y * D.sign u j x z < 0 := by
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  obtain ⟨ok',s',t',_⟩ := D.data.info j
  obtain ⟨a,b,c⟩ := D.pair_of_ends i x y e
  obtain ⟨d,g,h⟩ := D.pair_of_ends j x z f
  exact vertex_frame inj D.data.generic ok ok' s t s' t' (fun eq => diff (Subtype.ext eq))
    a b d g c h


end Decomposition

end
end WeakSakuma.Position
end
end

/-! ## MixedFrame -/
section

/-!
# Independent transverse interpolation

Orthogonality to a face normal and positivity against the other normal
both persist under convex combinations. Apply the determinant product
directly to the two interpolated vectors. The unmixed endpoint case
also gives the signs needed to orient the double curves.
-/
@[expose] public section
namespace WeakSakuma.Position.Decomposition
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}
    {D : Decomposition K v W Z} {G : Coords V → Coords V}

private theorem mixed_sign (h : D.Field u G) (i : Pieces K Z) {x y : Coords V}
    (ends : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    vol (combine v y.1 - combine v x.1)
      ((1-s) • combine v (G x).1 + s • combine v (G y).1)
      ((1-t) • combine v (G x).2 + t • combine v (G y).2) * D.sign u i x y < 0 := by
  have l := h x i (ends.imp And.left And.left)
  have r := h y i (ends.symm.imp And.right And.right)
  obtain ⟨ok,a,b,_⟩ := D.data.info i
  obtain ⟨hx,hy,ne⟩ := D.pair_of_ends i _ _ ends
  have cancel {S : Finset V} {p q A B : V → ℝ} (c : S.card = 3) (hp : p ∈ K.core S)
      (hq : q ∈ K.core S) (ta : Tangent p A) (tb : Tangent q B) (w : ℝ) :
      dot (normalAt u v S) ((1-w) • combine v A + w • combine v B) = 0 := by
    rw [dot_combo,normal_cancel u v c ta.1 (fun i hi => ta.2 i (hp.2 i hi)),
      normal_cancel u v c tb.1 (fun i hi => tb.2 i (hq.2 i hi)),mul_zero,mul_zero,add_zero]
  have nd : dot (normalAt u v i.val.2) (combine v y.1 - combine v x.1) = 0 := by
    rw [hx.2.2,hy.2.2]
    exact normal_chord u v b hx.2.1 hy.2.1
  rw [sign,pairSign,det_dot (normal_chord u v a hx.1 hy.1) nd
    (cancel a hx.1 hy.1 l.1 r.1 s),
    ← mix_combine,← mix_combine]
  exact mul_neg_of_pos_of_neg (l.2.2.2.mix r.2.2.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
    (neg_lt_zero.mpr (mul_pos (l.2.2.1.mix r.2.2.1 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _))
      (pair_motion_pos D.data.generic ok a b hx hy ne)))

theorem Field.mixed (h : D.Field u G) (i : Pieces K Z) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, vol (combine v (D.b i).1 - combine v (D.a i).1)
      ((1-s) • combine v (G (D.a i)).1 + s • combine v (G (D.b i)).1)
      ((1-t) • combine v (G (D.a i)).2 + t • combine v (G (D.b i)).2) ≠ 0 :=
  fun _ hs _ ht => left_ne_zero_of_mul (mixed_sign h i (.inl ⟨rfl,rfl⟩) hs ht).ne

theorem Field.branch_sign (h : D.Field u G) (i : Pieces K Z) {x y : Coords V}
    (ends : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i) :
    vol (combine v y.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) *
      D.sign u i x y < 0 := by
  have z : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  simpa only [sub_zero,one_smul,zero_smul,add_zero] using mixed_sign h i ends z z

theorem Field.turn (h : D.Field u G) (inj : u.Coherent K)
    (i j : Pieces K Z) (ne : i ≠ j) (x y z : Coords V)
    (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (f : x = D.a j ∧ z = D.b j ∨ x = D.b j ∧ z = D.a j) :
    vol (combine v y.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) *
      vol (combine v z.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) < 0 := by
  have neg := (D.adjacent inj i j ne x y z e f).2
  have p := mul_pos_of_neg_of_neg (h.branch_sign i e) (h.branch_sign j f)
  rw [mul_mul_mul_comm] at p
  exact lt_of_not_ge fun a => p.not_ge (mul_nonpos_of_nonneg_of_nonpos a neg.le)

end
end WeakSakuma.Position.Decomposition
end
end

/-! ## CycleParameter -/
section

/-!
# Parametrizing a simple closed polygon

The circle is obtained from n unit intervals. Both the angular and
linear parameters identify the terminal endpoint of an interval with
the beginning of the next. On the half-open intervals both are injective.
-/
@[expose] public section
namespace WeakSakuma.SegmentCycle
open Set Function Topology
noncomputable section
variable {n : ℕ} [NeZero n]

def angle (p : Fin n × I) : T := modOne ((p.1.val+p.2.val)/n)

omit [NeZero n] in
theorem angle_cont : Continuous (angle (n := n)) := by
  have ci : Continuous (fun i : Fin n => (i.val:ℝ)) := continuous_of_discreteTopology
  exact modOne_cont.comp
    (((ci.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)).div_const _)

theorem angle_surj : Surjective (angle (n := n)) := by
  intro x
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico x
  have h : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let a := t*n
  have ha : 0 ≤ a := mul_nonneg ht.1 h.le
  have ha' : a < n := (mul_lt_mul_of_pos_right ht.2 h).trans_eq (one_mul _)
  let i : Fin n := ⟨⌊a⌋₊,(Nat.floor_lt ha).mpr ha'⟩
  refine ⟨(i,⟨a-i.val,sub_nonneg.mpr (Nat.floor_le ha),
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one a)).le⟩),congrArg modOne ?_⟩
  change (i.val+(a-i.val))/(n:ℝ) = _
  rw [add_sub_cancel,div_eq_iff h.ne']

theorem angle_succ (i : Fin n) : angle (i,1) = angle (i+1,0) := by
  have h : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  change modOne ((i.val+1:ℝ)/n) = modOne (((i+1).val + 0 : ℝ)/n)
  rw [add_zero]
  by_cases c : i.val + 1 < n
  · rw [Fin.val_add_one_of_lt' c, Nat.cast_add,Nat.cast_one]
  have e : i.val + 1 = n := le_antisymm i.isLt (not_lt.mp c)
  have s : (i+1).val = 0 := by
    change (i.val + 1 % n) % n = 0
    rw [Nat.add_mod_mod,e,Nat.mod_self]
  rw [s,Nat.cast_zero,zero_div,modOne_zero,show (i.val:ℝ)+1 = n by exact_mod_cast e,
    div_self h.ne']
  exact AddCircle.coe_period _

def short (p : Fin n × I) : Prop := p.2.val < 1

theorem angle_inj {p q : Fin n × I} (hp : short p) (hq : short q)
    (eq : angle p = angle q) : p = q := by
  have h : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have bound (z : Fin n × I) (hz : short z) : (z.1.val+z.2.val)/n ∈ Ico (0:ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (by positivity) z.2.property.1) h.le,(div_lt_one h).mpr ?_⟩
    have i : (z.1.val:ℝ)+1 ≤ n := by exact_mod_cast z.1.isLt
    exact lt_of_lt_of_le (add_lt_add_right hz _) i
  have inj := AddCircle.injOn_coe_Ico (1:ℝ) 0
  rw [zero_add] at inj
  have e := (div_left_inj₀ h.ne').mp (inj (bound p hp) (bound q hq) eq)
  have index (z : Fin n × I) (a : short z) : ⌊(z.1.val:ℝ)+z.2.val⌋₊ = z.1.val :=
    (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) z.2.property.1)).mpr
      ⟨le_add_of_nonneg_right z.2.property.1,add_lt_add_right a _⟩
  have same : p.1 = q.1 := Fin.ext (by rw [← index p hp,← index q hq,e])
  rw [same] at e
  exact Prod.ext same (Subtype.ext (add_left_cancel e))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Fin n → E)

def point (p : Fin n × I) : E := s p.1 + p.2.val • (s (p.1+1)-s p.1)

theorem point_cont : Continuous (point s) := by
  have a : Continuous s := continuous_of_discreteTopology
  have b : Continuous (fun i : Fin n => s (i+1)-s i) := continuous_of_discreteTopology
  exact (a.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul (b.comp continuous_fst))

theorem point_range :
    range (point s) = ⋃ i, segment ℝ (s i) (s (i+1)) := by
  ext x
  simp only [segment_eq_image',mem_iUnion,mem_image,mem_range,Prod.exists,Subtype.exists,exists_prop,point]

theorem normalize (p : Fin n × I) :
    ∃ q, short q ∧ angle p = angle q ∧ point s p = point s q := by
  rcases p.2.property.2.eq_or_lt with e | lt
  · exact ⟨(p.1+1,0),zero_lt_one,
      (congrArg angle (show p = (p.1,1) from Prod.ext rfl (Subtype.ext e))).trans (angle_succ p.1),
      by simp [point,e]⟩
  exact ⟨p,lt,rfl,rfl⟩

theorem point_inj (ne : ∀ i, s i ≠ s (i+1)) (hs : Injective s)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (s i) (s (i+1)),
      x ∈ segment ℝ (s j) (s (j+1)) → x = s i ∨ x = s (i+1))
    {p q : Fin n × I} (hp : short p) (hq : short q)
    (eq : point s p = point s q) : p = q := by
  have inj (i : Fin n) : Injective (fun t : I => point s (i,t)) := by
    intro t u e
    exact Subtype.ext (smul_left_injective ℝ (sub_ne_zero.mpr (ne i).symm)
      (add_left_cancel e))
  have endpoint {r z : Fin n × I} (hr : short r) (e : point s r = point s z)
      (d : r.1 ≠ z.1) : point s r = s r.1 := by
    have mem (w : Fin n × I) : point s w ∈ segment ℝ (s w.1) (s (w.1+1)) := by
      rw [segment_eq_image']
      exact ⟨w.2.val,w.2.property,rfl⟩
    refine (meet _ _ d _ (mem r) (e.symm ▸ mem z)).resolve_right ?_
    intro last
    have bad : r.2 = 1 := inj r.1 (last.trans (by simp [point]))
    exact hr.ne (congrArg Subtype.val bad)
  have same : p.1 = q.1 := by
    by_contra d
    exact d (hs ((endpoint hp eq d).symm.trans (eq.trans (endpoint hq eq.symm (Ne.symm d)))))
  obtain ⟨i,t⟩ := p
  obtain ⟨j,u⟩ := q
  change i = j at same
  subst j
  exact Prod.ext rfl (inj i eq)

theorem circle (ne : ∀ i, s i ≠ s (i+1)) (hs : Injective s)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (s i) (s (i+1)),
      x ∈ segment ℝ (s j) (s (j+1)) → x = s i ∨ x = s (i+1)) :
    ∃ γ : T → E, IsEmbedding γ ∧ range γ = ⋃ i, segment ℝ (s i) (s (i+1)) := by
  have same (p q : Fin n × I) : angle p = angle q ↔ point s p = point s q := by
    obtain ⟨p',h,ep,fp⟩ := normalize s p
    obtain ⟨q',k,eq,fq⟩ := normalize s q
    rw [ep,eq,fp,fq]
    exact ⟨fun e => congrArg _ (angle_inj h k e),fun e => congrArg _ (point_inj s ne hs meet h k e)⟩
  obtain ⟨r,hr⟩ := (angle_surj (n := n)).hasRightInverse
  have eq : (point s ∘ r) ∘ angle = point s := funext fun p => (same _ _).mp (hr _)
  have quot := IsQuotientMap.of_surjective_continuous (angle_surj (n := n)) angle_cont
  have cg : Continuous (point s ∘ r) := quot.continuous_iff.mpr (by rw [eq]; exact point_cont s)
  have ig : Injective (point s ∘ r) := fun {x y} e =>
    (hr x).symm.trans (((same (r x) (r y)).mpr e).trans (hr y))
  refine ⟨_,(cg.isClosedEmbedding ig).isEmbedding,?_⟩
  rw [← (angle_surj (n := n)).range_comp (point s ∘ r),eq,point_range]

end
end WeakSakuma.SegmentCycle
end
end

/-! ## CycleGraph -/
section

/-!
# Ordering the edges of a degree two graph

A step first reverses an edge and then switches the edge at the
new vertex. A walk to a reversed edge would reflect to a fixed
vertex or edge. The two directions therefore form distinct periodic
orbits. Choose one of each pair and list its edges in cyclic order.
-/
@[expose] public section
namespace WeakSakuma
open Set Function
open scoped Classical
noncomputable section

theorem cycle_graph {D : Type} [Finite D] (r s : D → D)
    (ri : Involutive r) (si : Involutive s) (rn : ∀ x, r x ≠ x) (sn : ∀ x, s x ≠ x) :
    ∃ (L : Type) (_ : Fintype L) (n : L → ℕ) (nz : ∀ l, NeZero (n l))
      (e : ∀ l, Fin (n l) → D),
      (∀ l, Injective (e l)) ∧
      (∀ l m, l ≠ m → Disjoint (range (e l)) (range (e m))) ∧
      (∀ x, ∃ l i, e l i = x ∨ e l i = r x) ∧
      (∀ l i m j, e l i ≠ r (e m j)) ∧
      ∀ l, letI := nz l
           ∀ i, e l (i+1) = s (r (e l i)) := by
  let f := s ∘ r
  have inj : Injective f := si.injective.comp ri.injective
  have back (x) : f (r (f x)) = r x := by simp only [f,comp_apply,ri _,si _]
  have never (n : ℕ) (x : D) : f^[n] x ≠ r x := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      match n with
      | 0 => exact (rn x).symm
      | 1 => exact sn (r x)
      | k+2 =>
        intro h
        rw [iterate_succ_apply',iterate_succ_apply] at h
        exact ih k (by omega) (f x) (inj (h.trans (back x).symm))
  let O := periodicOrbit f
  have per := inj.mem_periodicPts
  let C (x) : Set (Cycle D) := {O x,O (r x)}
  have flip (x) : C (r x) = C x := by simp only [C,ri _,pair_comm (O (r x)) (O x)]
  have step (x) : C (f x) = C x := by
    have h := periodicOrbit_apply_eq (per (r (f x)))
    rw [back] at h
    simp only [C,O,periodicOrbit_apply_eq (per x),h]
  let L := ↥(range C)
  let d (l : L) := l.property.choose
  have hd (l : L) : C (d l) = l.val := l.property.choose_spec
  let n (l) := minimalPeriod f (d l)
  have nz (l) : NeZero (n l) := ⟨(minimalPeriod_pos_of_mem_periodicPts (per _)).ne'⟩
  let e (l) (i : Fin (n l)) := f^[i.val] (d l)
  have tag (l i) : C (e l i) = l.val := by
    suffices h : ∀ k : ℕ, C (f^[k] (d l)) = l.val from h i.val
    intro k
    induction k with
    | zero => exact hd l
    | succ k ih => rw [iterate_succ_apply',step,ih]
  refine ⟨L,Fintype.ofFinite L,n,nz,e,?_,?_,?_,?_,?_⟩
  · exact fun l i j h => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := f) (x := d l) i.isLt j.isLt).mp h)
  · intro l m ne
    apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    exact ne (Subtype.ext (by rw [← tag l i,← tag m j,h]))
  · intro x
    let l : L := ⟨C x,x,rfl⟩
    have hit (y) (hy : O (d l) = O y) : ∃ i, e l i = y := by
      have mem : y ∈ O (d l) := hy.symm ▸ self_mem_periodicOrbit (per y)
      obtain ⟨k,h⟩ := (mem_periodicOrbit_iff (per _)).mp mem
      exact ⟨⟨k % n l,Nat.mod_lt _ (NeZero.pos _)⟩,iterate_mod_minimalPeriod_eq.trans h⟩
    have hx : O (d l) ∈ C x := by
      change O (d l) ∈ l.val
      rw [← hd]
      exact mem_insert _ _
    rcases mem_insert_iff.mp hx with h|h
    · obtain ⟨i,hi⟩ := hit _ h
      exact ⟨l,i,.inl hi⟩
    obtain ⟨i,hi⟩ := hit _ (mem_singleton_iff.mp h)
    exact ⟨l,i,.inr hi⟩
  · intro l i m j h
    obtain rfl : l = m := Subtype.ext (by rw [← tag l i,← tag m j,h,flip])
    have hit : r (e l j) ∈ O (e l j) := by
      rw [← h]
      change e l i ∈ periodicOrbit f (f^[j.val] (d l))
      rw [periodicOrbit_apply_iterate_eq (per _) _]
      exact iterate_mem_periodicOrbit (per _) _
    obtain ⟨k,hk⟩ := (mem_periodicOrbit_iff (per _)).mp hit
    exact never k _ hk
  intro l i
  change f^[(i+1).val] (d l) = f (f^[i.val] (d l))
  rw [← iterate_succ_apply' f,Nat.succ_eq_add_one]
  have eq : (i+1).val = (i.val+1) % n l := Nat.add_mod_mod i.val 1 (n l)
  rw [eq]
  exact iterate_mod_minimalPeriod_eq

end
end WeakSakuma
end
end

/-! ## StarNerve -/
section


/-!
# The closed patch nerve of the top level

Enlarge the lifted patches to an open cover with the same finite intersections
and connected members. A point of the cover moves within one of its original
patches to the barycenter of its support. This puts it simultaneously in all
the original patches whose enlargements contained it. Consequently every
two-element-valued cocycle of the closed patch nerve is exact at termination.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower Terminal
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

/-- A point belongs to the enlargement if the label is positive there and
every lifted patch through the point meets the original lifted patch. -/
def enlarged (r : Projection L.stage B) (i : Fin n) : Set B.X :=
  {p | 0 < (r.q p).val (L.v i) ∧ ∀ j, p ∈ L.piece B j → (L.piece B i ∩ L.piece B j).Nonempty}

theorem projected (r : Projection L.stage B) {p : B.X} {i : Fin n}
    (hp : p ∈ L.piece B i) : r.q p ∈ L.patch i := by
  rw [← L.piece_target r i]
  exact ⟨p,hp,rfl⟩

theorem piece_sub (r : Projection L.stage B) (i : Fin n) : L.piece B i ⊆ L.enlarged r i :=
  fun p hp => ⟨L.pos.trans_le (L.projected r hp),fun _ h => ⟨p,hp,h⟩⟩

theorem mem_piece_of_meet (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) {i j : Fin n} (h : (L.piece B i ∩ L.piece B j).Nonempty)
    {p : B.X} (hp : p ∈ L.piece B j) (hpi : r.q p ∈ L.patch i) : p ∈ L.piece B i := by
  rw [← L.piece_target r i] at hpi
  obtain ⟨q,hq,hqp⟩ := hpi
  exact (L.coincide_of_meet tr r h hq hp hqp) ▸ hq

theorem bw_center (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) (x : ↥K.points) :
    ∃ y : ↥K.points, (∀ v, x.val v = 0 → y.val v = 0) ∧
      ∀ v, 0 < x.val v → a < y.val v := by
  classical
  let S := Finset.univ.filter fun v => x.val v ≠ 0
  have eq : (↑S : Set V) = {v | x.val v ≠ 0} := by ext; simp [S]
  have count : S.card ≤ 4 := by
    rw [← Set.ncard_coe_finset,eq]
    exact dim _ x.property
  have ne : S.Nonempty := by
    by_contra h
    have hz (v) : x.val v = 0 := by
      by_contra hv
      exact h ⟨v,by simp [S,hv]⟩
    have total := K.total _ x.property
    simp [hz] at total
  have pos : (0:ℝ) < S.card := by exact_mod_cast ne.card_pos
  let y := fun v => if v ∈ S then (1 / S.card : ℝ) else 0
  have sub (v) (h : x.val v = 0) : y v = 0 := by simp [y,S,h]
  have mem : y ∈ K.points := by
    apply K.face _ x.property y _ _ sub
    · intro v
      unfold y
      split <;> positivity
    simp only [y,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel pos.ne'
  refine ⟨⟨y,mem⟩,sub,fun v hv => ?_⟩
  change a < y v
  rw [show y v = (1/S.card:ℝ) by simp [y,S,hv.ne']]
  exact small.trans_le (one_div_le_one_div_of_le pos (by exact_mod_cast count))

variable {L}

end
end WeakSakuma.StarGraph
end
end

/-! ## StarCells -/
section


/-!
# Finite polyhedral realization of every ascent level

For each lifted piece i, use the barycentric coordinate of its label
on the open enlargement of i and use zero elsewhere. On each lifted
piece this is a linear function of the original coordinates. The extra
coordinates separate the different preimages of the same base point.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

theorem enlarged_on_piece (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    {p : B.X} {j : Fin n} (hj : p ∈ L.piece B j) (i : Fin n) :
    p ∈ L.enlarged r i ↔ 0 < (r.q p).val (L.v i) ∧ (L.piece B i ∩ L.piece B j).Nonempty := by
  refine ⟨fun hp => ⟨hp.1,hp.2 _ hj⟩,?_⟩
  rintro ⟨pos,h⟩
  obtain ⟨y,_,big⟩ := bw_center small dim (r.q p)
  have mem : y ∈ L.patch j := (big _ (L.piece_sub r j hj).1).le
  rw [← L.piece_target r j] at mem
  obtain ⟨q,hq,eq⟩ := mem
  subst y
  refine ⟨pos,fun k hk => ⟨q,L.mem_piece_of_meet tr r h hq (big _ pos).le,?_⟩⟩
  exact L.mem_piece_of_meet tr r ⟨p,hk,hj⟩ hq (big _ (L.piece_sub r k hk).1).le

open scoped Classical in
def coordinates (r : Projection L.stage B) (p : B.X) : (V → ℝ) × (Fin n → ℝ) :=
  ((r.q p).val,fun i => if p ∈ L.enlarged r i then (r.q p).val (L.v i) else 0)

open scoped Classical in
def linearCopy (B : Stage ↥L.block) (j : Fin n) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) × (Fin n → ℝ) :=
  LinearMap.id.prod (LinearMap.pi fun i =>
    if (L.piece B i ∩ L.piece B j).Nonempty then LinearMap.proj (L.v i) else 0)

theorem linear_on_piece (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    {p : B.X} {j : Fin n} (hj : p ∈ L.piece B j) :
    L.coordinates r p = L.linearCopy B j (r.q p).val := by
  classical
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [coordinates,linearCopy,LinearMap.prod_apply,
    L.enlarged_on_piece tr r small dim hj i]
  by_cases h : (L.piece B i ∩ L.piece B j).Nonempty
  · by_cases pos : 0 < (r.q p).val (L.v i)
    · simp [h,pos]
    have z := le_antisymm (le_of_not_gt pos) (K.nonneg _ (r.q p).property (L.v i))
    simp [h,z]
  simp [h]

theorem coordinates_continuous (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    Continuous (L.coordinates r) := by
  apply (locallyFinite_of_finite (L.piece B)).continuous
  · exact eq_univ_of_forall (fun p => mem_iUnion.mpr (L.piece_cover full p))
  · exact fun j => (L.piece_compact B j).isClosed
  intro j
  exact ((L.linearCopy B j).continuous_of_finiteDimensional.comp
    r.cont.subtype_val).continuousOn.congr fun _ h => L.linear_on_piece tr r small dim h

theorem coordinates_embedding (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    IsClosedEmbedding (L.coordinates r) := by
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  letI : CompactSpace B.X := full.compact
  apply (L.coordinates_continuous full tr r small dim).isClosedEmbedding
  intro p q eq
  obtain ⟨i,hi⟩ := L.piece_cover full p
  obtain ⟨j,hj⟩ := L.piece_cover full q
  have same : r.q p = r.q q := Subtype.ext (congrArg Prod.fst eq)
  have h : q ∈ L.enlarged r i := by
    by_contra hq
    have eqi := congrFun (congrArg Prod.snd eq) i
    simp only [coordinates,if_pos (L.piece_sub r i hi),if_neg hq] at eqi
    exact (L.piece_sub r i hi).1.ne' eqi
  exact L.coincide_of_meet tr r (h.2 j hj) hi hj same

section Cell
variable (v : V) (a : ℝ) (s : Set V)

/-- An original simplex truncated to keep the coordinate v at least a. -/
def truncated (v : V) (a : ℝ) (s : Set V) : Set (V → ℝ) :=
  {x | (∀ w, 0 ≤ x w) ∧ (∑ w, x w) = 1 ∧ (∀ w ∉ s, x w = 0) ∧ a ≤ x v}

open scoped Classical in
def corner (v : V) (a : ℝ) (w u : V) : ℝ :=
  (if u = v then a else 0) + (if u = w then 1-a else 0)

theorem convex_truncated : Convex ℝ (truncated v a s) := by
  rintro x ⟨xn,xt,xs,xv⟩ y ⟨yn,yt,ys,yv⟩ b c hb hc hbc
  refine ⟨fun w => add_nonneg (mul_nonneg hb (xn w)) (mul_nonneg hc (yn w)),?_,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      xt,yt,mul_one,hbc]
  · intro w hw
    simp [xs w hw,ys w hw]
  have le := add_le_add (mul_le_mul_of_nonneg_left xv hb) (mul_le_mul_of_nonneg_left yv hc)
  rw [← add_mul,hbc,one_mul] at le
  exact le

theorem corner_mem (ha : 0 ≤ a) (hl : a < 1) (hv : v ∈ s) {w : V} (hw : w ∈ s) :
    corner v a w ∈ truncated v a s := by
  classical
  refine ⟨fun u => ?_,?_,fun u hu => ?_,?_⟩
  · exact add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg (sub_nonneg.mpr hl.le) le_rfl)
  · simp only [corner,Finset.sum_add_distrib]
    simp
  · have n : u ≠ v := fun h => hu (h.symm ▸ hv)
    have m : u ≠ w := fun h => hu (h.symm ▸ hw)
    simp [corner,n,m]
  simp only [corner,if_true]
  exact le_add_of_nonneg_right (ite_nonneg (sub_nonneg.mpr hl.le) le_rfl)

theorem truncated_hull (ha : 0 ≤ a) (hl : a < 1) (hv : v ∈ s) :
    truncated v a s = convexHull ℝ (corner v a '' s) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min (image_subset_iff.mpr
    fun _ hw => corner_mem v a s ha hl hv hw) (convex_truncated v a s))
  rintro x ⟨xn,xt,xs,xv⟩
  let b (u : V) := if u = v then a else 0
  let t (u : V) := (x u - b u) * (1-a)⁻¹
  have hpos : 0 < 1-a := sub_pos.mpr hl
  have nonneg (u : V) (_ : u ∈ s.toFinset) : 0 ≤ t u := by
    apply mul_nonneg _ (inv_nonneg.mpr hpos.le)
    unfold b
    split
    · subst u
      exact sub_nonneg.mpr xv
    exact sub_nonneg.mpr (xn _)
  have mass : ∑ u ∈ s.toFinset, x u = 1 :=
    (Finset.sum_subset (Finset.subset_univ _)
      (fun u _ h => xs u (by simpa using h))).trans xt
  have total : ∑ u ∈ s.toFinset, t u = 1 := by
    simp only [t,← Finset.sum_mul,Finset.sum_sub_distrib,mass]
    have sb : ∑ u ∈ s.toFinset, b u = a := by simp [b,hv]
    rw [sb,mul_inv_cancel₀ hpos.ne']
  have bary : ∑ u ∈ s.toFinset, t u • corner v a u = x := by
    funext w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,corner,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,total,one_mul]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq]
    by_cases h : w ∈ s
    · rw [if_pos (Set.mem_toFinset.mpr h)]
      change b w + (x w - b w) * (1 - a)⁻¹ * (1-a) = x w
      rw [mul_assoc,inv_mul_cancel₀ hpos.ne',mul_one,add_sub_cancel]
    have n : w ≠ v := fun e => h (e.symm ▸ hv)
    simp [n,h,xs w h]
  rw [← bary]
  exact (convex_convexHull ℝ _).sum_mem nonneg total fun u hu =>
    subset_convexHull ℝ _ ⟨u,Set.mem_toFinset.mp hu,rfl⟩

end Cell


end
end WeakSakuma.StarGraph
end
end

/-! ## Frontier -/
section


/-!
# Local product at a truncated vertex star frontier

A direction common to the active coordinates, balanced by a larger coordinate,
makes the maximum of their excesses exactly the second product coordinate.
-/

@[expose] public section
namespace WeakSakuma.Frontier

open Set Topology
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V}

def height (A : Finset V) (hA : A.Nonempty) (a : ℝ) (x : V → ℝ) : ℝ :=
  A.sup' hA (fun i => x i - a)

def face (K : Tower.Complex V) (A : Finset V) (hA : A.Nonempty) (a : ℝ) : Set ↥K.points :=
  {x | height A hA a x.val = 0}

def region (K : Tower.Complex V) (A : Finset V) (a : ℝ) : Set ↥K.points :=
  {y | ∃ i ∈ A, a ≤ y.val i}

section Height

variable (A : Finset V) (hA : A.Nonempty) (a : ℝ)

omit [Fintype V] in
theorem continuous_height : Continuous (height A hA a) :=
  Continuous.finset_sup'_apply (f := fun i (y : V → ℝ) => y i - a) hA
    (fun i _ => (continuous_apply i).sub continuous_const)

omit [Fintype V] in
theorem height_eq (y : V → ℝ) : ∃ i ∈ A, height A hA a y = y i - a :=
  Finset.exists_mem_eq_sup' hA _

omit [Fintype V] in
theorem le_height (y : V → ℝ) {i : V} (hi : i ∈ A) : y i - a ≤ height A hA a y :=
  Finset.le_sup' (fun j => y j - a) hi

omit [Fintype V] in
theorem height_zero (x : V → ℝ) (hx : ∀ i ∈ A, x i = a) : height A hA a x = 0 := by
  obtain ⟨i,hi,he⟩ := height_eq A hA a x
  rw [he, hx i hi, sub_self]

theorem mem_region (y : ↥K.points) : y ∈ region K A a ↔ 0 ≤ height A hA a y.val := by
  constructor
  · rintro ⟨i,hi,hy⟩
    exact (sub_nonneg.mpr hy).trans (le_height A hA a y.val hi)
  · intro hy
    obtain ⟨i,hi,he⟩ := height_eq A hA a y.val
    rw [he] at hy
    exact ⟨i,hi,sub_nonneg.mp hy⟩

end Height

section Shift

variable [DecidableEq V] (A : Finset V) (w : V)

def dir (i : V) : ℝ :=
  (if i ∈ A then (1 : ℝ) else 0) - (if i = w then (A.card : ℝ) else 0)

def shift (y : V → ℝ) (t : ℝ) (i : V) := y i + t * dir A w i

def active : Set (V → ℝ) := {y | ∀ i ∈ insert w A, 0 < y i}

theorem dir_sum : ∑ i, dir A w i = 0 := by
  simp [dir,Finset.sum_sub_distrib,Finset.sum_ite_mem]

omit [Fintype V] in
theorem shift_active (hw : w ∉ A) (y : V → ℝ) (t : ℝ) {i : V} (hi : i ∈ A) :
    shift A w y t i = y i + t := by
  have ne : i ≠ w := fun e => hw (e ▸ hi)
  simp [shift,dir,hi,ne]

omit [Fintype V] in
theorem shift_inactive (y : V → ℝ) (t : ℝ) {i : V} (hi : i ∉ insert w A) :
    shift A w y t i = y i := by
  simp only [Finset.mem_insert,not_or] at hi
  simp [shift,dir,hi.1,hi.2]

omit [Fintype V] in
theorem shift_zero (y : V → ℝ) : shift A w y 0 = y := by
  ext i
  simp [shift]

omit [Fintype V] in
theorem shift_cancel (y : V → ℝ) (t : ℝ) : shift A w (shift A w y t) (-t) = y := by
  ext i
  simp [shift]

omit [Fintype V] in
theorem shift_undo (y : V → ℝ) (t : ℝ) : shift A w (shift A w y (-t)) t = y := by
  simpa only [neg_neg] using shift_cancel A w y (-t)

omit [Fintype V] in
theorem height_shift (hA : A.Nonempty) (a : ℝ) (hw : w ∉ A) (y : V → ℝ) (t : ℝ) :
    height A hA a (shift A w y t) = height A hA a y + t := by
  apply le_antisymm
  · obtain ⟨i,hi,he⟩ := height_eq A hA a (shift A w y t)
    rw [he,shift_active A w hw y t hi]
    linarith [le_height A hA a y hi]
  · obtain ⟨i,hi,he⟩ := height_eq A hA a y
    have e := le_height A hA a (shift A w y t) hi
    rw [shift_active A w hw y t hi] at e
    linarith

omit [Fintype V] in
theorem continuous_shift {X : Type*} [TopologicalSpace X] {y : X → V → ℝ} {t : X → ℝ}
    (cy : Continuous y) (ct : Continuous t) :
    Continuous fun x => shift A w (y x) (t x) :=
  continuous_pi fun i => ((continuous_apply i).comp cy).add (ct.mul continuous_const)

omit [Fintype V] in
theorem isOpen_active : IsOpen (active A w) := by
  have he : active A w = ⋂ i ∈ insert w A, {y : V → ℝ | 0 < y i} := by
    ext x
    simp [active]
  rw [he]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)

omit [Fintype V] in
theorem support_shift (y : V → ℝ) (t : ℝ) (hy : y ∈ active A w)
    (ht : shift A w y t ∈ active A w) (i : V) : shift A w y t i = 0 ↔ y i = 0 := by
  by_cases hi : i ∈ insert w A
  · exact iff_of_false (ht i hi).ne' (hy i hi).ne'
  rw [shift_inactive A w y t hi]

theorem mem_shift (y : ↥K.points) (t : ℝ) (hy : y.val ∈ active A w)
    (ht : shift A w y.val t ∈ active A w) : shift A w y.val t ∈ K.points := by
  refine K.face _ y.property _ ?_ ?_ fun i => (support_shift A w _ _ hy ht i).mpr
  · intro i
    by_cases hi : i ∈ insert w A
    · exact (ht i hi).le
    rw [shift_inactive A w _ _ hi]
    exact K.nonneg _ y.property i
  · simp only [shift,Finset.sum_add_distrib,← Finset.mul_sum,K.total _ y.property,
      dir_sum,mul_zero,add_zero]

end Shift

section Product

variable [DecidableEq V] (K : Tower.Complex V) (A : Finset V) (hA : A.Nonempty) (a : ℝ) (w : V)

def source : Set ↥K.points := {y | y.val ∈ active A w ∧
  shift A w y.val (-height A hA a y.val) ∈ active A w}

def target : Set (↥(face K A hA a) × ℝ) := {p | p.1.val.val ∈ active A w ∧
  shift A w p.1.val.val p.2 ∈ active A w}

theorem open_source : IsOpen (source K A hA a w) :=
  ((isOpen_active A w).preimage continuous_subtype_val).inter
    ((isOpen_active A w).preimage (continuous_shift A w continuous_subtype_val
      ((continuous_height A hA a).comp continuous_subtype_val).neg))

theorem open_target : IsOpen (target K A hA a w) := by
  have cy : Continuous (fun p : ↥(face K A hA a) × ℝ => p.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  exact ((isOpen_active A w).preimage cy).inter
    ((isOpen_active A w).preimage (continuous_shift A w cy continuous_snd))

theorem mem_source (ha : 0 < a) (x : ↥K.points) (hx : ∀ i ∈ A, x.val i = a)
    (hw : a < x.val w) : x ∈ source K A hA a w := by
  have h : x.val ∈ active A w := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha.trans hw
    · exact ha.trans_eq (hx i hi).symm
  refine ⟨h,?_⟩
  rw [height_zero A hA a _ hx,neg_zero,shift_zero]
  exact h

def forward (hw : w ∉ A) (y : ↥(source K A hA a w)) : ↥(target K A hA a w) :=
  ⟨(⟨⟨shift A w y.val.val (-height A hA a y.val.val),
         mem_shift A w y.val _ y.property.1 y.property.2⟩,by
      change height A hA a (shift A w y.val.val _) = 0
      rw [height_shift A w hA a hw,add_neg_cancel]⟩,
    height A hA a y.val.val), by
      refine ⟨y.property.2,?_⟩
      change shift A w (shift A w y.val.val (-height A hA a y.val.val))
        (height A hA a y.val.val) ∈ active A w
      rw [shift_undo]
      exact y.property.1⟩

def backward (hw : w ∉ A) (p : ↥(target K A hA a w)) : ↥(source K A hA a w) :=
  ⟨⟨shift A w p.val.1.val.val p.val.2,mem_shift A w p.val.1.val _ p.property.1 p.property.2⟩,by
    refine ⟨p.property.2,?_⟩
    change shift A w (shift A w p.val.1.val.val p.val.2)
      (-height A hA a (shift A w p.val.1.val.val p.val.2)) ∈ active A w
    have hp : height A hA a p.val.1.val.val = 0 := p.val.1.property
    rw [height_shift A w hA a hw,hp,zero_add,shift_cancel]
    exact p.property.1⟩

def product (hw : w ∉ A) : ↥(source K A hA a w) ≃ₜ ↥(target K A hA a w) where
  toFun := forward K A hA a w hw
  invFun := backward K A hA a w hw
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact shift_undo A w y.val.val (height A hA a y.val.val)
  right_inv p := by
    have hp : height A hA a p.val.1.val.val = 0 := p.val.1.property
    have ht : height A hA a (shift A w p.val.1.val.val p.val.2) = p.val.2 := by
      rw [height_shift A w hA a hw,hp,zero_add]
    apply Subtype.ext
    refine Prod.ext ?_ ht
    apply Subtype.ext
    apply Subtype.ext
    change shift A w (shift A w p.val.1.val.val p.val.2)
      (-height A hA a (shift A w p.val.1.val.val p.val.2)) = p.val.1.val.val
    rw [ht,shift_cancel]
  continuous_toFun := by
    have cy : Continuous (fun y : ↥(source K A hA a w) => y.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have ct := (continuous_height A hA a).comp cy
    exact ((((continuous_shift A w cy ct.neg).subtype_mk _).subtype_mk _).prodMk ct).subtype_mk _
  continuous_invFun := by
    have cy : Continuous (fun p : ↥(target K A hA a w) => p.val.1.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val.fst)
    exact ((continuous_shift A w cy continuous_subtype_val.snd).subtype_mk _).subtype_mk _

end Product

end
end WeakSakuma.Frontier
end
end

/-! ## Link -/
section


/-!
# The transverse chart from the ordinary edge link

The link of an edge is used in its unbounded conical realization. Only two
vertices of the smallest simplex are needed. A second transfer fixes the
coordinate of the first vertex. The total weight determines the other one.
The free coordinates lie in the cone on the link of this edge.
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V}

def showsFace (i w : V) (p y : V → ℝ) : Prop :=
  ∀ v, y v = 0 ↔ v ≠ i ∧ v ≠ w ∧ p v = 0

/-- The coordinates away from the edge are nonnegative, with arbitrary
total weight. Their support joined to the edge must span a simplex. -/
def cone (K : Tower.Complex V) (i w : V) : Set (V → ℝ) :=
  {p | p i = 0 ∧ p w = 0 ∧ (∀ v, 0 ≤ p v) ∧ ∃ y : ↥K.points, showsFace i w p y.val}

def coneBoundary (D : Set ↥K.points) (i w : V) : Set ↥(cone K i w) :=
  {p | ∃ y ∈ D, showsFace i w p.val y.val}

/-- The old boundary is a union of faces. Each edge has the usual plane
or half-plane charts on the cone over its link. -/
structure EdgeCharts (K : Tower.Complex V) (D : Set ↥K.points) : Prop where
  support : ∀ x y : ↥K.points, (∀ v, x.val v = 0 ↔ y.val v = 0) → (x ∈ D ↔ y ∈ D)
  edge : ∀ i w : V, i ≠ w → ∀ p : ↥(cone K i w), SectionChart (coneBoundary D i w) p

section Eliminate

variable [DecidableEq V] (i w : V) (a : ℝ)

def forget (y : V → ℝ) (v : V) : ℝ := if v = i ∨ v = w then 0 else y v

def restore (p : V → ℝ) (v : V) : ℝ :=
  p v + (if v = i then a else 0) + (if v = w then 1 - a - ∑ u, p u else 0)

omit [Fintype V] in
theorem continuous_forget : Continuous (forget i w) := by
  refine continuous_pi fun v => ?_
  unfold forget
  split
  · exact continuous_const
  · exact continuous_apply _

theorem continuous_restore : Continuous (restore i w a) := by
  refine continuous_pi fun v => ?_
  unfold restore
  split <;> split <;> fun_prop

theorem restore_sum (p : V → ℝ) : ∑ v, restore i w a p v = 1 := by
  simp [restore,Finset.sum_add_distrib]
  ring

theorem restore_forget (h : i ≠ w) (y : V → ℝ) (hi : y i = a) (hy : ∑ v, y v = 1) :
    restore i w a (forget i w y) = y := by
  have dec : y = fun v => forget i w y v + (if v = i then a else 0) +
      (if v = w then y w else 0) := by
    ext v
    by_cases e : v = i
    · subst v; simp [forget,h,hi]
    by_cases f : v = w
    · subst v; simp [forget,h.symm]
    simp [forget,e,f]
  have eq : ∑ v, forget i w y v + a + y w = 1 := by
    rw [dec] at hy
    simpa [Finset.sum_add_distrib] using hy
  have eval : 1 - a - ∑ v, forget i w y v = y w := by linarith
  unfold restore
  simpa only [restore,eval] using dec.symm

theorem forget_restore (p : ↥(cone K i w)) : forget i w (restore i w a p.val) = p.val := by
  ext v
  by_cases e : v = i
  · subst v; simp [forget,p.property.1]
  by_cases f : v = w
  · subst v; simp [forget,p.property.2.1]
  simp [forget,restore,e,f]

omit [Fintype V] in
theorem forget_shows (y : V → ℝ) (hi : 0 < y i) (hw : 0 < y w) :
    showsFace i w (forget i w y) y := by
  intro v
  by_cases e : v = i
  · subst v; simp [hi.ne']
  by_cases f : v = w
  · subst v; simp [hw.ne']
  simp [forget,e,f]

theorem forget_mem (y : ↥K.points) (hi : 0 < y.val i) (hw : 0 < y.val w) :
    forget i w y.val ∈ cone K i w := by
  refine ⟨by simp [forget],by simp [forget],?_,y,forget_shows i w _ hi hw⟩
  intro v
  unfold forget
  split
  · exact le_rfl
  exact K.nonneg _ y.property _

theorem restore_mem (p : ↥(cone K i w)) (hi : 0 < restore i w a p.val i)
    (hw : 0 < restore i w a p.val w) : restore i w a p.val ∈ K.points := by
  obtain ⟨y,h⟩ := p.property.2.2.2
  refine K.face _ y.property _ ?_ (restore_sum i w a _) ?_
  · intro v
    by_cases e : v = i
    · exact e.symm ▸ hi.le
    by_cases f : v = w
    · exact f.symm ▸ hw.le
    simpa [restore,e,f] using p.property.2.2.1 v
  · intro v hv
    obtain ⟨e,f,g⟩ := (h v).mp hv
    simp [restore,e,f,g]

end Eliminate

section SectionTransfer

variable [DecidableEq V] (A : Finset V) (hA : A.Nonempty) (a : ℝ) (i w : V)

def fixCoord (y : V → ℝ) := shift A w y (a - y i)

def fixHeight (y : V → ℝ) := shift A w y (-height A hA a y)

omit [Fintype V] in
theorem continuous_fixCoord : Continuous (fixCoord A a i w) :=
  continuous_shift A w continuous_id (continuous_const.sub (continuous_apply i))

omit [Fintype V] in
theorem continuous_fixHeight : Continuous (fixHeight A hA a w) :=
  continuous_shift A w continuous_id (continuous_height A hA a).neg

omit [Fintype V] in
theorem fixCoord_apply (hi : i ∈ A) (hw : w ∉ A) (y : V → ℝ) : fixCoord A a i w y i = a := by
  unfold fixCoord
  rw [shift_active A w hw _ _ hi]
  ring

omit [Fintype V] in
theorem fixHeight_apply (hw : w ∉ A) (y : V → ℝ) : height A hA a (fixHeight A hA a w y) = 0 := by
  unfold fixHeight
  rw [height_shift A w hA a hw,add_neg_cancel]

omit [Fintype V] in
theorem height_coord (hw : w ∉ A) (y : V → ℝ) (hy : height A hA a y = 0) :
    fixHeight A hA a w (fixCoord A a i w y) = y := by
  unfold fixHeight fixCoord
  rw [height_shift A w hA a hw,hy,zero_add,shift_cancel]

omit [Fintype V] in
theorem coord_height (hi : i ∈ A) (hw : w ∉ A) (y : V → ℝ) (hy : y i = a) :
    fixCoord A a i w (fixHeight A hA a w y) = y := by
  unfold fixCoord fixHeight
  rw [shift_active A w hw _ _ hi,hy,sub_add_cancel_left,shift_cancel]

def sectionSource (K : Tower.Complex V) : Set ↥(face K A hA a) :=
  {y | y.val.val ∈ active A w ∧ fixCoord A a i w y.val.val ∈ active A w}

def sectionTarget (K : Tower.Complex V) : Set ↥(cone K i w) :=
  {p | restore i w a p.val ∈ active A w ∧
       fixHeight A hA a w (restore i w a p.val) ∈ active A w}

theorem open_sectionSource : IsOpen (sectionSource A hA a i w K) := by
  have c : Continuous (fun y : ↥(face K A hA a) => y.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((isOpen_active A w).preimage c).inter
    ((isOpen_active A w).preimage ((continuous_fixCoord A a i w).comp c))

theorem open_sectionTarget : IsOpen (sectionTarget A hA a i w K) := by
  have c : Continuous (fun p : ↥(cone K i w) => restore i w a p.val) :=
    (continuous_restore i w a).comp continuous_subtype_val
  exact ((isOpen_active A w).preimage c).inter
    ((isOpen_active A w).preimage ((continuous_fixHeight A hA a w).comp c))

theorem mem_sectionSource (ha : 0 < a) (x : ↥(face K A hA a))
    (hx : ∀ j ∈ A, x.val.val j = a) (hi : i ∈ A) (hw : a < x.val.val w) :
    x ∈ sectionSource A hA a i w K := by
  have h := (mem_source K A hA a w ha x.val hx hw).1
  refine ⟨h,?_⟩
  unfold fixCoord
  rw [hx i hi,sub_self,shift_zero]
  exact h

theorem fixed_mem (y : ↥(sectionSource A hA a i w K)) :
    fixCoord A a i w y.val.val.val ∈ K.points :=
  mem_shift A w y.val.val _ y.property.1 y.property.2

theorem fixed_restore (hi : i ∈ A) (hw : w ∉ A) (y : ↥(sectionSource A hA a i w K)) :
    restore i w a (forget i w (fixCoord A a i w y.val.val.val)) = fixCoord A a i w y.val.val.val :=
  restore_forget i w a (fun e => hw (e ▸ hi)) _ (fixCoord_apply A a i w hi hw _)
    (K.total _ (fixed_mem A hA a i w y))

theorem restored_mem (hi : i ∈ A) (p : ↥(sectionTarget A hA a i w K)) :
    restore i w a p.val.val ∈ K.points :=
  restore_mem i w a p.val (p.property.1 i (Finset.mem_insert_of_mem hi))
    (p.property.1 w (Finset.mem_insert_self _ _))

theorem restored_coord (hi : i ∈ A) (hw : w ∉ A) (p : ↥(sectionTarget A hA a i w K)) :
    fixCoord A a i w (fixHeight A hA a w (restore i w a p.val.val)) = restore i w a p.val.val := by
  have ne : i ≠ w := fun e => hw (e ▸ hi)
  apply coord_height A hA a i w hi hw
  simp [restore,p.val.property.1,ne]

end SectionTransfer

section LinkModel

variable [DecidableEq V] (K : Tower.Complex V)
    (A : Finset V) (hA : A.Nonempty) (a : ℝ) (i w : V) (hi : i ∈ A) (hw : w ∉ A)

def toLink (hi : i ∈ A) (hw : w ∉ A) (y : ↥(sectionSource A hA a i w K)) :
    ↥(sectionTarget A hA a i w K) :=
  ⟨⟨forget i w (fixCoord A a i w y.val.val.val),forget_mem i w
    ⟨_,fixed_mem A hA a i w y⟩ (y.property.2 i (Finset.mem_insert_of_mem hi))
    (y.property.2 w (Finset.mem_insert_self _ _))⟩,by
      change restore i w a (forget i w (fixCoord A a i w y.val.val.val)) ∈ active A w ∧
        fixHeight A hA a w (restore i w a (forget i w (fixCoord A a i w y.val.val.val))) ∈ active A w
      rw [fixed_restore A hA a i w hi hw y,height_coord A hA a i w hw _ y.val.property]
      exact ⟨y.property.2,y.property.1⟩⟩

def fromLink (hi : i ∈ A) (hw : w ∉ A) (p : ↥(sectionTarget A hA a i w K)) :
    ↥(sectionSource A hA a i w K) :=
  ⟨⟨⟨fixHeight A hA a w (restore i w a p.val.val),
      mem_shift A w ⟨_,restored_mem A hA a i w hi p⟩ _ p.property.1 p.property.2⟩,
      fixHeight_apply A hA a w hw _⟩,by
    refine ⟨p.property.2,?_⟩
    change fixCoord A a i w (fixHeight A hA a w (restore i w a p.val.val)) ∈ active A w
    rw [restored_coord A hA a i w hi hw p]
    exact p.property.1⟩

def linkModel (hi : i ∈ A) (hw : w ∉ A) :
    ↥(sectionSource A hA a i w K) ≃ₜ ↥(sectionTarget A hA a i w K) where
  toFun := toLink K A hA a i w hi hw
  invFun := fromLink K A hA a i w hi hw
  left_inv y := by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    change fixHeight A hA a w (restore i w a (forget i w (fixCoord A a i w y.val.val.val))) =
      y.val.val.val
    rw [fixed_restore A hA a i w hi hw y,height_coord A hA a i w hw _ y.val.property]
  right_inv p := by
    refine Subtype.ext (Subtype.ext ?_)
    change forget i w (fixCoord A a i w (fixHeight A hA a w (restore i w a p.val.val))) = p.val.val
    rw [restored_coord A hA a i w hi hw p,forget_restore i w a p.val]
  continuous_toFun := by
    have c : Continuous (fun y : ↥(sectionSource A hA a i w K) => y.val.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (((continuous_forget i w).comp ((continuous_fixCoord A a i w).comp c)).subtype_mk
      _).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun p : ↥(sectionTarget A hA a i w K) => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((((continuous_fixHeight A hA a w).comp ((continuous_restore i w a).comp c)).subtype_mk
      _).subtype_mk _).subtype_mk _

include hi hw in
theorem linkModel_support (y : ↥(sectionSource A hA a i w K)) :
    showsFace i w (linkModel K A hA a i w hi hw y).val.val y.val.val.val :=
  fun v => (support_shift A w _ _ y.property.1 y.property.2 v).symm.trans
    (forget_shows i w _ (y.property.2 i (Finset.mem_insert_of_mem hi))
      (y.property.2 w (Finset.mem_insert_self _ _)) v)

end LinkModel

theorem section_transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set X} {D : Set Y} {U : Set X} {W : Set Y} {x : X}
    (op : IsOpen U) (hx : x ∈ U) (ow : IsOpen W) (e : ↥U ≃ₜ ↥W)
    (base : ∀ p : ↥U, p.val ∈ B ↔ (e p).val ∈ D)
    (h : SectionChart D (e ⟨x,hx⟩).val) : SectionChart B x := by
  obtain ⟨f,src,act⟩ := chart_on_open op hx (ow.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  have edge (p : X) (hp : p ∈ f.source) : p ∈ B ↔ f p ∈ D := by
    obtain ⟨hu,eq⟩ := act p hp
    rw [eq]
    exact base ⟨p,hu⟩
  have eq : f x = (e ⟨x,hx⟩).val := (act x src).choose_spec
  rw [← eq] at h
  rcases h with ⟨c,hc,hd⟩|⟨c,hc,hd⟩
  · left
    refine ⟨f.trans c,⟨src,hc⟩,disjoint_left.mpr ?_⟩
    intro p hp hB
    exact disjoint_left.mp hd hp.2 ((edge p hp.1).mp hB)
  exact Or.inr ⟨f.trans c,⟨src,hc⟩,fun p hp => (edge p hp.1).trans (hd _ hp.2)⟩

/-- Edge links suffice for the transverse chart, regardless of how many
active truncating hyperplanes meet at the point. -/
theorem section_of_edges {D : Set ↥K.points} (H : EdgeCharts K D)
    (A : Finset V) (hA : A.Nonempty) {a : ℝ} (ha : 0 < a)
    (x : ↥(face K A hA a)) (hx : ∀ i ∈ A, x.val.val i = a)
    (w : V) (hw : a < x.val.val w) : SectionChart (Subtype.val ⁻¹' D) x := by
  classical
  obtain ⟨i,hi⟩ := id hA
  have hn : w ∉ A := fun he => hw.ne' (hx w he)
  have ne : i ≠ w := fun e => hn (e ▸ hi)
  refine section_transport (open_sectionSource A hA a i w)
    (mem_sectionSource A hA a i w ha x hx hi hw) (open_sectionTarget A hA a i w)
    (linkModel K A hA a i w hi hn) ?_ (H.edge i w ne _)
  intro y
  have h := linkModel_support K A hA a i w hi hn y
  refine ⟨fun hv => ⟨y.val.val,hv,h⟩,?_⟩
  rintro ⟨z,hz,he⟩
  exact (H.support _ _ (fun v => (he v).trans (h v).symm)).mp hz

end
end WeakSakuma.Frontier
end
end

/-! ## EdgeLink -/
section


/-!
# Normalized edge links give all transverse charts

The normalized link is the usual simplicial one, of total weight one.
A homeomorphism with a circle or a closed semicircle extends radially to
the cone. In the interval case, only the endpoints belong to the old
boundary. The cone point lies on it too.
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Filter
noncomputable section

section Radial

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {T : Set F}

/-- A radial coordinate on a cone, allowed to dominate the ambient norm. -/
structure Radius (S : Set E) where
  r : E → ℝ
  cont : Continuous r
  zero : (0 : E) ∈ S
  stable : ∀ x ∈ S, ∀ c : ℝ, 0 < c → c • x ∈ S
  homogeneous : ∀ x ∈ S, ∀ c : ℝ, 0 ≤ c → r (c • x) = c * r x
  bound : ∀ x ∈ S, ‖x‖ ≤ r x

namespace Radius

variable (R : Radius S) (Q : Radius T)

def unit : Set E := {x | x ∈ S ∧ R.r x = 1}

theorem at_zero : R.r 0 = 0 := by
  simpa using R.homogeneous 0 R.zero 0 le_rfl

theorem pos (x : ↥S) (hx : x.val ≠ 0) : 0 < R.r x.val :=
  (norm_pos_iff.mpr hx).trans_le (R.bound _ x.property)

def normalize (x : ↥S) (hx : x.val ≠ 0) : ↥R.unit :=
  ⟨(R.r x.val)⁻¹ • x.val,
    R.stable _ x.property _ (inv_pos.mpr (R.pos x hx)),by
    rw [R.homogeneous _ x.property _ (inv_pos.mpr (R.pos x hx)).le,inv_mul_cancel₀ (R.pos x hx).ne']⟩

open Classical in
def lift (e : ↥R.unit → ↥Q.unit) (x : ↥S) : ↥T :=
  if hx : x.val = 0 then ⟨0,Q.zero⟩ else
    ⟨R.r x.val • (e (R.normalize x hx)).val,Q.stable _ (e _).property.1 _ (R.pos x hx)⟩

theorem lift_zero (e : ↥R.unit → ↥Q.unit) (x : ↥S) (hx : x.val = 0) :
    (R.lift Q e x).val = 0 := by
  simp only [lift,dif_pos hx]

theorem lift_ne (e : ↥R.unit → ↥Q.unit) (x : ↥S) (hx : x.val ≠ 0) :
    (R.lift Q e x).val = R.r x.val • (e (R.normalize x hx)).val := by
  simp only [lift,dif_neg hx]

theorem lift_radius (e : ↥R.unit → ↥Q.unit) (x : ↥S) :
    Q.r (R.lift Q e x).val = R.r x.val := by
  by_cases hx : x.val = 0
  · rw [lift_zero _ _ _ _ hx,hx,R.at_zero,Q.at_zero]
  rw [lift_ne _ _ _ _ hx,Q.homogeneous _ (e _).property.1 _ (R.pos x hx).le,
    (e _).property.2,mul_one]

theorem lift_inv (e : ↥R.unit ≃ₜ ↥Q.unit) (x : ↥S) : Q.lift R e.symm (R.lift Q e x) = x := by
  apply Subtype.ext
  by_cases hx : x.val = 0
  · rw [lift_zero _ _ _ _ (lift_zero _ _ _ _ hx),hx]
  have ne : (R.lift Q e x).val ≠ 0 := by
    intro z
    have h := R.lift_radius Q e x
    rw [z,Q.at_zero] at h
    exact (R.pos x hx).ne h
  have normed : Q.normalize (R.lift Q e x) ne = e (R.normalize x hx) := by
    apply Subtype.ext
    change (Q.r (R.lift Q e x).val)⁻¹ • (R.lift Q e x).val = _
    rw [R.lift_radius, R.lift_ne Q e x hx, inv_smul_smul₀ (R.pos x hx).ne']
  rw [Q.lift_ne R e.symm _ ne,normed,e.symm_apply_apply,R.lift_radius]
  exact smul_inv_smul₀ (R.pos x hx).ne' x.val

theorem lift_continuous (e : ↥R.unit ≃ₜ ↥Q.unit) : Continuous (R.lift Q e) := by
  have cr : Continuous fun x : ↥S => R.r x.val := R.cont.comp continuous_subtype_val
  have open' : IsOpen {x : ↥S | x.val ≠ 0} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  apply continuous_iff_continuousAt.mpr
  intro x
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  by_cases hx : x.val = 0
  · unfold ContinuousAt
    change Tendsto (fun y => (R.lift Q e y).val) (𝓝 x) (𝓝 (R.lift Q e x).val)
    rw [R.lift_zero Q e x hx]
    refine squeeze_zero_norm (a := fun y : ↥S => R.r y.val) (fun y =>
      (Q.bound _ (R.lift Q e y).property).trans_eq (R.lift_radius Q e y)) ?_
    have h := cr.tendsto x
    rw [hx,R.at_zero] at h
    exact h
  apply open'.continuousOn_iff.mp _ hx
  apply continuousOn_iff_continuous_restrict.mpr
  have cv : Continuous fun y : ↥{p : ↥S | p.val ≠ 0} => y.val.val :=
    continuous_subtype_val.comp continuous_subtype_val
  have c := R.cont.comp cv
  have cn : Continuous fun y : ↥{p : ↥S | p.val ≠ 0} => R.normalize y.val y.property :=
    ((c.inv₀ (fun y => (R.pos y.val y.property).ne')).smul cv).subtype_mk _
  exact (c.smul (continuous_subtype_val.comp (e.continuous.comp cn))).congr fun y =>
    (R.lift_ne Q e y.val y.property).symm

def extend (e : ↥R.unit ≃ₜ ↥Q.unit) : ↥S ≃ₜ ↥T where
  toFun := R.lift Q e
  invFun := Q.lift R e.symm
  left_inv := R.lift_inv Q e
  right_inv := Q.lift_inv R e.symm
  continuous_toFun := R.lift_continuous Q e
  continuous_invFun := Q.lift_continuous R e.symm

end Radius
end Radial

/-- The square and its upper half serve as polygonal circle and interval. -/
def fullPlane : Radius (univ : Set (ℝ × ℝ)) where
  r := (‖·‖)
  cont := continuous_norm
  zero := mem_univ _
  stable := fun _ _ _ _ => mem_univ _
  homogeneous := fun x _ c hc => by rw [norm_smul,Real.norm_of_nonneg hc]
  bound := fun _ _ => le_rfl

def upperPlane : Radius ({p : ℝ × ℝ | 0 ≤ p.2} : Set (ℝ × ℝ)) where
  r := (‖·‖)
  cont := continuous_norm
  zero := by simp
  stable := fun _ hp _ hc => mul_nonneg hc.le hp
  homogeneous := fun x _ c hc => by rw [norm_smul,Real.norm_of_nonneg hc]
  bound := fun _ _ => le_rfl

variable {V : Type} [Fintype V] {K : Tower.Complex V} {D : Set ↥K.points} {i w : V}

def normalized (K : Tower.Complex V) (i w : V) : Set (V → ℝ) :=
  {p | p ∈ cone K i w ∧ ∑ v, p v = 1}

/-- The usual boundary subcomplex condition and normalized edge links.
In the boundary case, the two endpoints are exactly the boundary link. -/
structure EdgeLinks (K : Tower.Complex V) (D : Set ↥K.points) : Prop where
  closedFace : ∀ x y : ↥K.points, x ∈ D → (∀ v, x.val v = 0 → y.val v = 0) → y ∈ D
  link : ∀ i w : V, i ≠ w → (cone K i w).Nonempty →
    ((∀ x ∈ D, x.val i = 0 ∨ x.val w = 0) ∧
      Nonempty (↥(normalized K i w) ≃ₜ ↥fullPlane.unit)) ∨
    (∃ e : ↥(normalized K i w) ≃ₜ ↥upperPlane.unit, ∀ x : ↥(normalized K i w),
      (⟨x.val,x.property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w ↔ (e x).val.2 = 0)

theorem cone_zero (ne : i ≠ w) (h : (cone K i w).Nonempty) : (0 : V → ℝ) ∈ cone K i w := by
  classical
  obtain ⟨p,hp⟩ := h
  obtain ⟨y,hy⟩ := hp.2.2.2
  let z : V → ℝ := fun v => (if v = i then 1 / 2 else 0) + (if v = w then 1 / 2 else 0)
  have hz : z ∈ K.points := by
    apply K.face _ y.property
    · intro v
      unfold z
      split <;> split <;> norm_num
    · simp [z,Finset.sum_add_distrib]
      norm_num
    · intro v hv
      obtain ⟨e,f,_⟩ := (hy v).mp hv
      simp [z,e,f]
  refine ⟨rfl,rfl,fun _ => le_rfl,⟨z,hz⟩,?_⟩
  intro v
  by_cases e : v = i
  · subst v; norm_num [z,ne]
  by_cases f : v = w
  · subst v; norm_num [z,ne.symm]
  simp [z,e,f]

theorem cone_smul (p : V → ℝ) (hp : p ∈ cone K i w) (c : ℝ) (hc : 0 < c) :
    c • p ∈ cone K i w := by
  refine ⟨by simp [hp.1],by simp [hp.2.1],fun v => mul_nonneg hc.le (hp.2.2.1 v),?_⟩
  obtain ⟨y,hy⟩ := hp.2.2.2
  refine ⟨y,fun v => ?_⟩
  simp [hy v,hc.ne']

def coneRadius (ne : i ≠ w) (h : (cone K i w).Nonempty) : Radius (cone K i w) where
  r p := ∑ v, p v
  cont := by fun_prop
  zero := cone_zero ne h
  stable := cone_smul
  homogeneous := fun p _ c _ => by simp [Finset.mul_sum]
  bound p hp := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun v _ => hp.2.2.1 v))).mpr ?_
    intro v
    rw [Real.norm_of_nonneg (hp.2.2.1 v)]
    exact Finset.single_le_sum (fun u _ => hp.2.2.1 u) (Finset.mem_univ v)

theorem same_boundary {p q : ↥(cone K i w)} (he : ∀ v, p.val v = 0 ↔ q.val v = 0) :
    p ∈ coneBoundary D i w ↔ q ∈ coneBoundary D i w := by
  unfold coneBoundary showsFace
  simp only [mem_setOf_eq,he]

theorem apex_boundary (H : EdgeLinks K D) {p q : ↥(cone K i w)} (h : p ∈ coneBoundary D i w)
    (hq : q.val = 0) : q ∈ coneBoundary D i w := by
  obtain ⟨x,hx,h₁⟩ := h
  obtain ⟨y,h₂⟩ := q.property.2.2.2
  refine ⟨y,H.closedFace x y hx ?_,h₂⟩
  intro v hv
  obtain ⟨e,f,_⟩ := (h₁ v).mp hv
  exact (h₂ v).mpr ⟨e,f,by simp [hq]⟩

theorem half_boundary (H : EdgeLinks K D) (ne : i ≠ w) (h : (cone K i w).Nonempty)
    (e : ↥(normalized K i w) ≃ₜ ↥upperPlane.unit)
    (he : ∀ x : ↥(normalized K i w),
      (⟨x.val,x.property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w ↔ (e x).val.2 = 0)
    (p : ↥(cone K i w)) :
    p ∈ coneBoundary D i w ↔ ((coneRadius ne h).extend upperPlane e p).val.2 = 0 := by
  let R := coneRadius ne h
  change p ∈ coneBoundary D i w ↔ (R.lift upperPlane e p).val.2 = 0
  by_cases hp : p.val = 0
  · let t : ↥upperPlane.unit := ⟨(1,0),by simp [Radius.unit,upperPlane,Prod.norm_def]⟩
    have ht : (e (e.symm t)).val.2 = 0 := by rw [e.apply_symm_apply]
    rw [R.lift_zero upperPlane e p hp]
    exact iff_of_true (apex_boundary H ((he _).mpr ht) hp) rfl
  let x : ↥(normalized K i w) := R.normalize p hp
  have hb : p ∈ coneBoundary D i w ↔ (⟨x.val,x.property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w := by
    apply same_boundary
    intro v
    change p.val v = 0 ↔ ((R.r p.val)⁻¹ • p.val) v = 0
    simp [(R.pos p hp).ne']
  rw [hb,he,R.lift_ne upperPlane e p hp]
  change (e x).val.2 = 0 ↔ R.r p.val * (e x).val.2 = 0
  simp [(R.pos p hp).ne']

theorem EdgeLinks.charts (H : EdgeLinks K D) : EdgeCharts K D where
  support x y hs := ⟨fun hx => H.closedFace x y hx fun v => (hs v).mp,
    fun hy => H.closedFace y x hy fun v => (hs v).mpr⟩
  edge i w ne p := by
    have h : (cone K i w).Nonempty := ⟨p.val,p.property⟩
    rcases H.link i w ne h with ⟨hi,⟨e⟩⟩|⟨e,he⟩
    · let f := ((coneRadius ne h).extend fullPlane e).trans (Homeomorph.Set.univ _)
      refine Or.inl ⟨f.toOpenPartialHomeomorph,mem_univ _,disjoint_left.mpr ?_⟩
      rintro q _ ⟨y,hy,hp⟩
      rcases hi y hy with h₁ | h₂
      · exact ((hp i).mp h₁).1 rfl
      · exact ((hp w).mp h₂).2.1 rfl
    · exact Or.inr ⟨((coneRadius ne h).extend upperPlane e).toOpenPartialHomeomorph,mem_univ _,
        fun q _ => half_boundary H ne h e he q⟩

end
end WeakSakuma.Frontier
end
end

/-! ## Walk -/
section

/-!
# A parametrization of the upper half of the unit square boundary
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Metric Function unitInterval
noncomputable section

def loopEq (b : Bool) (x y : I) : Prop :=
  x = y ∨ b = true ∧ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0)

def arc (x : I) : ↥upperPlane.unit :=
  ⟨(max (-1 : ℝ) (min 1 (4*x.val-2)),min 1 (2-|4*x.val-2|)), by
    have hx := x.property.1
    have hy := x.property.2
    change 0 ≤ min 1 (2-|4*x.val-2|) ∧
      ‖(max (-1 : ℝ) (min 1 (4*x.val-2)),min 1 (2-|4*x.val-2|))‖ = 1
    rw [Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs]
    have ub : |4*x.val-2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨le_min (by norm_num) (by linarith),?_⟩
    rw [abs_of_nonneg (le_min (show (0:ℝ) ≤ 1 by norm_num) (show 0 ≤ 2 - |4*x.val-2| by linarith))]
    rcases le_total (4*x.val-2) (-1) with h|h
    · rw [min_eq_right (by linarith : 4*x.val-2 ≤ 1),max_eq_left h,abs_neg,abs_one,max_eq_left (min_le_left _ _)]
    rcases le_total (4*x.val-2) 1 with u|u
    · have m := abs_le.mpr ⟨h,u⟩
      rw [min_eq_right u,max_eq_right h,min_eq_left (by linarith : 1 ≤ 2-|4*x.val-2|),max_eq_right m]
    rw [min_eq_left u,max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_one,max_eq_left (min_le_left _ _)]⟩

theorem arc_eq (x y : I) : arc x = arc y ↔ loopEq false x y := by
  have inv (t : I) : (arc t).val.1 * (2 - (arc t).val.2) = 4*t.val-2 := by
    simp only [arc]
    rcases le_total (4*t.val-2) (-1) with h|h
    · rw [min_eq_right (by linarith : 4*t.val-2 ≤ 1),max_eq_left h,abs_of_nonpos (by linarith),
        min_eq_right (by linarith)]
      ring
    rcases le_total (4*t.val-2) 1 with u|u
    · rw [min_eq_right u,max_eq_right h,min_eq_left (by have := abs_le.mpr ⟨h,u⟩; linarith)]
      ring
    rw [min_eq_left u,max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_nonneg (by linarith),
        min_eq_right (by linarith)]
    ring
  simp only [loopEq,Bool.false_eq_true,false_and,or_false]
  refine ⟨fun h => Subtype.ext ?_,congrArg arc⟩
  have := inv x
  rw [h,inv] at this
  linarith

theorem arc_end (t : I) : (arc t).val.2 = 0 ↔ t = 0 ∨ t = 1 := by
  simp only [arc,Subtype.ext_iff]
  change _ ↔ t.val = 0 ∨ t.val = 1
  have := t.property.1
  have := t.property.2
  grind

theorem arc_surj : Surjective arc := by
  rintro ⟨⟨x,y⟩,h⟩
  change 0 ≤ y ∧ ‖(x,y)‖ = 1 at h
  rw [Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs] at h
  rcases h with ⟨hy,h⟩
  have xy : (-1 ≤ x ∧ x ≤ 1 ∧ y = 1) ∨ (x = -1 ∧ y ≤ 1) ∨ (x = 1 ∧ y ≤ 1) := by
    rw [abs_of_nonneg hy] at h
    obtain ⟨a,b⟩ := max_le_iff.mp h.le
    rcases le_total |x| y with e|e
    · exact .inl ⟨(abs_le.mp a).1,(abs_le.mp a).2,(max_eq_right e).symm.trans h⟩
    rcases le_total 0 x with hx|hx
    · exact .inr (.inr ⟨(abs_of_nonneg hx).symm.trans ((max_eq_left e).symm.trans h),b⟩)
    exact .inr (.inl ⟨by rw [max_eq_left e,abs_of_nonpos hx] at h; linarith,b⟩)
  rcases xy with ⟨a,b,c⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨⟨(x+2)/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]
    rw [show 4*((x+2)/4)-2 = x by ring,min_eq_right b,max_eq_right a,min_eq_left (by have := abs_le.mpr ⟨a,b⟩; linarith)]
    exact ⟨rfl,c.symm⟩
  · refine ⟨⟨y/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]
    rw [show 4*(y/4)-2 = y-2 by ring,min_eq_right (by linarith : y-2 ≤ 1),max_eq_left (by linarith : y-2 ≤ -1),abs_of_nonpos (by linarith),min_eq_right (by linarith)]
    exact ⟨a.symm,by ring⟩
  · refine ⟨⟨1-y/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]
    rw [show 4*(1-y/4)-2 = 2-y by ring,min_eq_left (by linarith : 1 ≤ 2-y),max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_nonneg (by linarith),min_eq_right (by linarith)]
    exact ⟨a.symm,by ring⟩

end
end WeakSakuma.Frontier
end
end

/-! ## StarTarget -/
section


/-!
# The frontier of a union of lifted stars

A point of an ascent level has a full coordinate neighborhood in the
original space precisely when one of its incident labels is strict.
At all other points the incident labels determine a level set.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

/-- Distinct labels of the lifted patches containing a given point. -/
def labels (B : Stage ↥L.block) (x : B.X) : Finset V :=
  (finite_range fun i : {i // x ∈ L.piece B i} => L.v i.val).toFinset

theorem mem_labels {x : B.X} {v : V} :
    v ∈ L.labels B x ↔ ∃ i, x ∈ L.piece B i ∧ L.v i = v := by
  simp [labels]

theorem labels_nonempty (full : Full B) (x : B.X) : (L.labels B x).Nonempty := by
  obtain ⟨i,hi⟩ := L.piece_cover full x
  exact ⟨L.v i,L.mem_labels.mpr ⟨i,hi,rfl⟩⟩

theorem label_le (r : Projection L.stage B) (x : B.X) (v : V)
    (hv : v ∈ L.labels B x) : a ≤ (r.q x).val v := by
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  have mem : r.q x ∈ L.patch i := by
    rw [← L.piece_target r i]
    exact ⟨x,hi,rfl⟩
  exact mem

theorem mem_target (x : B.X) (y : ↥K.points) :
    y ∈ L.localTarget B x ↔ ∃ v ∈ L.labels B x, a ≤ y.val v := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨L.v i.val,L.mem_labels.mpr ⟨i.val,i.property,rfl⟩,hi⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩

/-- The segment to a vertex with large coordinate exits all incident
stars immediately if every distinguished coordinate is tied. -/
theorem target_interior (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (x : B.X) (y : ↥K.points) :
    y ∈ interior (L.localTarget B x) ↔ ∃ i, x ∈ L.piece B i ∧ a < y.val (L.v i) := by
  classical
  constructor
  · intro hy
    by_contra! h
    obtain ⟨w,hw⟩ := large y
    have nz := (L.pos.trans hw).ne'
    let p : ↥K.points := ⟨_,K.vertex_mem y.property nz⟩
    have sub : SameFace y p := same_of_sub fun v hv =>
      ite_eq_right (fun e : v = w => nz (e ▸ hv))
    have cont : Continuous (line y p sub) :=
      continuous_line continuous_const continuous_const continuous_id (fun _ => sub)
    have cl : (0:I) ∈ closure (Ioi 0) :=
      mem_closure_iff_nhdsWithin_neBot.mpr (nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩)
    obtain ⟨t,ht,pt⟩ := mem_closure_iff.mp cl _ (isOpen_interior.preimage cont)
      (by rw [mem_preimage,line_zero]; exact hy)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (interior_subset (show line y p sub t ∈
      interior (L.localTarget B x) from ht))
    have le := h i.val i.property
    have ne : L.v i.val ≠ w := fun e => hw.not_ge (e ▸ le)
    have z : p.val (L.v i.val) = 0 := if_neg ne
    change a ≤ (1-t.val) * y.val (L.v i.val) + t.val * p.val (L.v i.val) at hi
    rw [z,mul_zero,add_zero] at hi
    have hh := hi.trans (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr t.property.2))
    linarith [mul_pos (show 0 < t.val from pt) L.pos]
  rintro ⟨i,hx,hi⟩
  let U : Set ↥K.points := {p | a < p.val (L.v i)}
  have op : IsOpen U := isOpen_lt continuous_const
    ((continuous_apply (L.v i)).comp continuous_subtype_val)
  have sub : U ⊆ L.localTarget B x := fun p hp =>
    mem_iUnion.mpr ⟨⟨i,hx⟩,(show a < p.val (L.v i) from hp).le⟩
  exact interior_maximal sub op hi

theorem regular_iff (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w) (x : B.X) :
    (∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e) ↔
    ∃ i, x ∈ L.piece B i ∧ a < (r.q x).val (L.v i) := by
  rw [← L.target_interior large x (r.q x)]
  refine ⟨?_,L.chart_strict full tr r x⟩
  rintro ⟨e,he,eq⟩
  rw [← L.incident_target r x,eq]
  exact mem_interior_iff_mem_nhds.mpr (e.image_mem_nhds he (mem_interior_iff_mem_nhds.mp (L.incident_neighborhood full x)))

theorem labels_eq_of_irregular (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w) (x : B.X)
    (hx : ¬ ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e) :
    ∀ v ∈ L.labels B x, (r.q x).val v = a := by
  intro v hv
  refine le_antisymm (le_of_not_gt ?_) (L.label_le r x v hv)
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  exact fun h => hx ((L.regular_iff full tr r large x).mpr ⟨i,hi,h⟩)

theorem target_region (x : B.X) :
    L.localTarget B x = Frontier.region K (L.labels B x) a :=
  Set.ext (L.mem_target x)

theorem regular_nearby_iff (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (x p : B.X) (hp : p ∈ interior (L.incident B x)) :
    (∃ e : OpenPartialHomeomorph B.X ↥K.points, p ∈ e.source ∧ r.q = e) ↔
    0 < Frontier.height (L.labels B x) (L.labels_nonempty full x) a (r.q p).val := by
  rw [Frontier.height,Finset.lt_sup'_iff]
  constructor
  · rintro ⟨e,he,eq⟩
    have hh : r.q p ∈ interior (L.localTarget B x) := by
      rw [← L.incident_target r x,eq]
      exact mem_interior_iff_mem_nhds.mpr (e.image_mem_nhds he (mem_interior_iff_mem_nhds.mp hp))
    obtain ⟨i,hi,h⟩ := (L.target_interior large x _).mp hh
    exact ⟨L.v i,L.mem_labels.mpr ⟨i,hi,rfl⟩,sub_pos.mpr h⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  have strict := sub_pos.mp h
  have mem : r.q p ∈ L.patch i := strict.le
  rw [← L.piece_target r i] at mem
  obtain ⟨q,hq,hqp⟩ := mem
  have hinc : q ∈ L.incident B x := mem_iUnion.mpr ⟨⟨i,hi⟩,hq⟩
  obtain rfl := L.inj_incident tr r x (interior_subset hp) hinc hqp.symm
  exact (L.regular_iff full tr r large _).mpr ⟨i,hq,strict⟩

end
end WeakSakuma.StarGraph
end
end

/-! ## FrontierCharts -/
section


/-!
# Boundary charts on the levels of a tower of truncated stars

The boundary at each level is the complement of the points with a full
projection chart and interior image. Near a point without a full chart,
the incident star coordinates identify the new part of the boundary
with a zero section. Its intersection with the old boundary is a corner.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block} {O : Set ↥K.points}

/-- A full chart pulls back the starting atlas. At tied labels the
same large coordinate defines the signed product chart and the
transverse chart of an edge link. -/
theorem boundary_charts (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (old : HasBoundaryCharts Oᶜ)
    (edges : Frontier.EdgeCharts K Oᶜ) :
    HasBoundaryCharts (regularPart r.q O)ᶜ := by
  classical
  intro x hx
  by_cases reg : ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e
  · have xb : r.q x ∈ Oᶜ := fun h => hx ⟨h,reg⟩
    obtain ⟨e,src,eq⟩ := reg
    refine BoundaryChartAt.pullback (e := e) (D := Oᶜ) src ?_ ?_
    · intro y hy
      rw [← show r.q y = e y from congrFun eq y]
      exact ⟨fun h h' => h ⟨h',e,hy,eq⟩,fun h h' => h h'.1⟩
    rw [← show r.q x = e x from congrFun eq x]
    exact old _ xb
  let A := L.labels B x
  have hA : A.Nonempty := L.labels_nonempty full x
  have tied : ∀ i ∈ A, (r.q x).val i = a := L.labels_eq_of_irregular full tr r large x reg
  obtain ⟨w,hw⟩ := large (r.q x)
  have hn : w ∉ A := fun h => hw.ne' (tied w h)
  let k := Frontier.product K A hA a w hn
  have model := L.chart tr r x
  rw [L.target_region x] at model
  obtain ⟨e,proj⟩ := model
  let F : Set ↥(Frontier.region K A a) :=
    {p | p.val ∈ Oᶜ ∨ Frontier.height A hA a p.val.val = 0}
  have nb := L.incident_neighborhood full x
  refine BoundaryChartAt.of_subspace (D := F) isOpen_interior nb interior_subset e ?_ ?_
  · intro p hp
    change ¬ (r.q p.val ∈ O ∧ ∃ d : OpenPartialHomeomorph B.X ↥K.points,
      p.val ∈ d.source ∧ r.q = d) ↔
      (e p).val ∈ Oᶜ ∨ Frontier.height A hA a (e p).val.val = 0
    have nn := (Frontier.mem_region A hA a (e p).val).mp (e p).property
    rw [L.regular_nearby_iff full tr r large x p.val hp,← proj p]
    constructor
    · intro h
      by_cases o : (e p).val ∈ O
      · exact .inr (le_antisymm (le_of_not_gt (fun lt => h ⟨o,lt⟩)) nn)
      exact .inl o
    rintro (h|h) ⟨o,lt⟩
    · exact h o
    exact lt.ne' h
  let z := e ⟨x,interior_subset nb⟩
  have ex : z.val = r.q x := proj _
  have zu : z.val ∈ Frontier.source K A hA a w := by
    rw [ex]
    exact Frontier.mem_source K A hA a w L.pos (r.q x) tied hw
  obtain ⟨g,src,act⟩ := chart_on_open (Frontier.open_source K A hA a w) zu
    ((Frontier.open_target K A hA a w).isOpenEmbedding_subtypeVal.comp k.isOpenEmbedding)
  refine BoundaryChartAt.of_product (z := z) (D := Subtype.val ⁻¹' Oᶜ) g src ?_ ?_ ?_
  · intro p hp
    rw [(act p hp).choose_spec]
    exact Frontier.mem_region A hA a p
  · intro p hp
    obtain ⟨hu,hg⟩ := act p.val hp
    rw [hg]
    exact or_congr (edges.support _ p.val
      (Frontier.support_shift A w _ _ hu.1 hu.2)).symm Iff.rfl
  rw [(act z.val src).choose_spec]
  change SectionChart _ (k ⟨z.val,zu⟩).val.1
  have center : (k ⟨z.val,zu⟩).val.1.val.val = (r.q x).val := by
    change Frontier.shift A w z.val.val (-Frontier.height A hA a z.val.val) = _
    rw [ex,Frontier.height_zero A hA a _ tied,neg_zero,Frontier.shift_zero]
  refine Frontier.section_of_edges edges A hA L.pos _ ?_ w ?_
  · rw [center]; exact tied
  rw [center]; exact hw

end
end WeakSakuma.StarGraph
end
end

/-! ## ExteriorBoundary -/
section


/-!
# The old boundary of a compact exterior

On the boundary of a sup norm ball one nonzero signed coordinate
determines a direction chart. Use the norm as an independent coordinate.
This also works at edges and vertices of the cube. The same construction
in a normal square and a local coordinate on the circle give the charts
on the tube, with the opposite sign for the inward direction.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial Metric
noncomputable section

namespace ExteriorBoundary

variable {E : Type} [NormedAddCommGroup E]

theorem norm_pos (u : E) : 0 < ‖((1:ℝ),u)‖ := by
  rw [Prod.norm_def,norm_one]
  exact lt_max_of_lt_left zero_lt_one

/-- The norm of the input is the last coordinate. -/
def polar (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    OpenPartialHomeomorph (ℝ × E) (E × ℝ) where
  source := {p | 0 < p.1}
  target := {p | 0 < p.2}
  toFun p := (p.1⁻¹ • p.2, ‖p‖)
  invFun p := (p.2 / ‖((1:ℝ),p.1)‖) • ((1:ℝ),p.1)
  map_source' := by
    intro p hp
    change 0 < p.1 at hp
    change 0 < ‖p‖
    rw [Prod.norm_def,Real.norm_of_nonneg hp.le]
    exact lt_max_of_lt_left hp
  map_target' := by
    intro p hp
    change 0 < p.2 at hp
    change 0 < (p.2 / ‖((1:ℝ),p.1)‖) * 1
    rw [mul_one]
    exact div_pos hp (norm_pos _)
  left_inv' := by
    intro p hp
    change 0 < p.1 at hp
    let q : ℝ × E := (1,p.1⁻¹ • p.2)
    have eq : p.1 • q = p := Prod.ext (mul_one _) (smul_inv_smul₀ hp.ne' _)
    change (‖p‖ / ‖q‖) • q = p
    have h : ‖p‖ / ‖q‖ = p.1 := by
      apply (div_eq_iff (norm_pos _).ne').mpr
      exact (congrArg norm eq).symm.trans (by rw [norm_smul,Real.norm_of_nonneg hp.le])
    rw [h,eq]
  right_inv' := by
    intro p hp
    let r := p.2 / ‖((1:ℝ),p.1)‖
    have pos : 0 < r := div_pos hp (norm_pos _)
    refine Prod.ext ?_ ?_
    · change (r * 1)⁻¹ • (r • p.1) = p.1
      rw [mul_one,inv_smul_smul₀ pos.ne']
    change ‖r • ((1:ℝ),p.1)‖ = p.2
    rw [norm_smul,Real.norm_of_nonneg pos.le]
    exact div_mul_cancel₀ _ (norm_pos _).ne'
  open_source := isOpen_lt continuous_const continuous_fst
  open_target := isOpen_lt continuous_const continuous_snd
  continuousOn_toFun := by
    have c : ContinuousOn (fun p : ℝ × E => p.1⁻¹) {p | 0 < p.1} :=
      continuous_fst.continuousOn.inv₀ (fun p h => (show 0 < p.1 from h).ne')
    exact (c.smul continuous_snd.continuousOn).prodMk continuous_norm.continuousOn
  continuousOn_invFun := by
    have c : Continuous (fun p : E × ℝ => ((1:ℝ),p.1)) :=
      continuous_const.prodMk continuous_fst
    exact ((continuous_snd.div c.norm (fun _ => (norm_pos _).ne')).smul c).continuousOn

def reverse (E : Type) [NormedAddCommGroup E] : E ≃ₜ E where
  toFun p := -p
  invFun p := -p
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

theorem positive_axis {p : ℝ × E} (hp : p.1 ≠ 0) :
    ∃ e : (ℝ × E) ≃ₜ (ℝ × E), 0 < (e p).1 ∧ ∀ x, ‖e x‖ = ‖x‖ := by
  rcases lt_or_gt_of_ne hp with h | h
  · exact ⟨reverse _,neg_pos.mpr h,fun _ => norm_neg _⟩
  exact ⟨Homeomorph.refl _,h,fun _ => rfl⟩

theorem square_axis {p : ℝ × ℝ} (hp : p ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), 0 < (e p).1 ∧ ∀ x, ‖e x‖ = ‖x‖ := by
  by_cases h : p.1 = 0
  · have ne : p.2 ≠ 0 := fun e => hp (Prod.ext h e)
    let k := Homeomorph.prodComm ℝ ℝ
    obtain ⟨e,a,b⟩ := positive_axis (p := k p) ne
    refine ⟨k.trans e,a,fun x => (b _).trans ?_⟩
    rw [Prod.norm_def,Prod.norm_def]
    exact max_comm _ _
  exact positive_axis h

theorem cube_axis {p : R3} (hp : p ≠ 0) :
    ∃ e : R3 ≃ₜ R3, 0 < (e p).1 ∧ ∀ x, ‖e x‖ = ‖x‖ := by
  by_cases h : p.1 = 0
  · have ne : p.2 ≠ 0 := fun e => hp (Prod.ext h e)
    obtain ⟨e,a,b⟩ := square_axis ne
    let k := ((Homeomorph.prodComm ℝ (ℝ × ℝ)).trans
      (e.prodCongr (Homeomorph.refl ℝ))).trans (Homeomorph.prodAssoc ℝ ℝ ℝ)
    refine ⟨k,a,fun x => ?_⟩
    change ‖((e x.2).1,(e x.2).2,x.1)‖ = ‖x‖
    rw [Prod.norm_def,Prod.norm_def,← max_assoc,← Prod.norm_def (e x.2),b,Prod.norm_def x,max_comm]
  exact positive_axis h

theorem angle (s : T) : ∃ c : OpenPartialHomeomorph T ℝ, s ∈ c.source := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨e,he,eq⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph a
  have h : e a = s := (congrFun eq a).symm.trans ha
  exact ⟨e.symm,h ▸ e.map_source he⟩

def subtract (r : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := x-r
  invFun x := x+r
  left_inv := fun _ => sub_add_cancel _ _
  right_inv := fun _ => add_sub_cancel_right _ _
  continuous_toFun := continuous_id.sub continuous_const
  continuous_invFun := continuous_id.add continuous_const

theorem cube {x : R3} (ne : x ≠ 0) (R : ℝ) :
    ∃ c : OpenPartialHomeomorph R3 ((ℝ × ℝ) × ℝ), x ∈ c.source ∧
      ∀ p, (c p).2 = R - ‖p‖ := by
  obtain ⟨e,pos,iso⟩ := cube_axis ne
  let f := (Homeomorph.refl (ℝ × ℝ)).prodCongr ((subtract R).trans (reverse ℝ))
  refine ⟨(e.toOpenPartialHomeomorph.trans (polar (ℝ × ℝ))).trans f.toOpenPartialHomeomorph,
    ⟨⟨mem_univ _,pos⟩,mem_univ _⟩,?_⟩
  intro p
  change -(‖e p‖ - R) = _
  rw [neg_sub,iso]

theorem tube {x : Domain} (ne : x.2 ≠ 0) :
    ∃ c : OpenPartialHomeomorph Domain ((ℝ × ℝ) × ℝ), x ∈ c.source ∧
      ∀ p, (c p).2 = ‖p.2‖ - 1 := by
  obtain ⟨e,pos,iso⟩ := square_axis ne
  obtain ⟨c,mem⟩ := angle x.1
  let f := (Homeomorph.prodAssoc ℝ ℝ ℝ).symm.trans
    ((Homeomorph.refl (ℝ × ℝ)).prodCongr (subtract 1))
  refine ⟨(c.prod (e.toOpenPartialHomeomorph.trans (polar ℝ))).trans f.toOpenPartialHomeomorph,
    ⟨⟨mem,mem_univ _,pos⟩,mem_univ _⟩,?_⟩
  intro p
  change ‖e p.2‖ - 1 = _
  rw [iso]

variable {F : Domain → R3} {R : ℝ}

theorem tube_inverse (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    ∃ e : OpenPartialHomeomorph R3 Domain, e.source = F '' OpenDouble ∧
      ∀ p ∈ e.source, e p ∈ OpenDouble ∧ F (e p) = p := by
  letI : CompactSpace ↥DoubleTube := isCompact_iff_compactSpace.mp compact_double
  letI : Nonempty ↥OpenDouble := ⟨⟨(0,0),by simp [OpenDouble]⟩⟩
  have op : IsOpen OpenDouble := isOpen_lt continuous_snd.norm continuous_const
  have sub : OpenDouble ⊆ DoubleTube := fun _ h => (show _ < (2:ℝ) from h).le
  have emb : IsEmbedding (DoubleTube.domRestrict F) :=
    ((cf.comp continuous_subtype_val).isClosedEmbedding
      (fun x y h => Subtype.ext (hi x.property y.property h))).isEmbedding
  have ee : IsOpenEmbedding (OpenDouble.domRestrict F) :=
    ⟨emb.comp (.inclusion sub),by rw [range_restrict]; exact ho⟩
  let i := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : OpenDouble → Domain)
  let j := ee.toOpenPartialHomeomorph _
  have eq : j.target = F '' OpenDouble := by
    simp only [j,IsOpenEmbedding.toOpenPartialHomeomorph_target,range_restrict]
  refine ⟨j.symm.trans i,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    change j.target ∩ j.symm ⁻¹' univ = _
    rw [preimage_univ,inter_univ,eq]
  intro p hp
  exact ⟨(j.symm p).property,j.right_inv hp.1⟩

theorem radial_cut {z : ↥(exterior F R)}
    (e : OpenPartialHomeomorph R3 ((ℝ × ℝ) × ℝ)) (src : z.val ∈ e.source)
    (cut : ∀ p ∈ e.source, p ∈ exterior F R ↔ 0 ≤ (e p).2)
    (strict : ∀ p ∈ e.source, p ∈ inside F R ↔ 0 < (e p).2) :
    BoundaryChartAt ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ z := by
  refine BoundaryChartAt.of_product (D := ∅) e src cut ?_
    (.inl ⟨OpenPartialHomeomorph.refl _,mem_univ _,disjoint_empty _⟩)
  intro p hp
  have h := (cut _ hp).mp p.property
  change (p.val ∉ inside F R) ↔ False ∨ _
  rw [strict _ hp,false_or,not_lt]
  exact ⟨fun a => le_antisymm a h,fun a => a.le⟩

theorem outer {z : ↥(exterior F R)} (cf : Continuous F) (hr : 0 < R)
    (hz : z.val ∉ F '' Tube) (notin : z.val ∉ inside F R) :
    BoundaryChartAt ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ z := by
  have ne : z.val ≠ 0 := fun eq => notin ⟨eq.symm ▸ mem_ball_self hr,hz⟩
  obtain ⟨c,src,coord⟩ := cube ne R
  let e := c.restrOpen _ (compact_tube.image cf).isClosed.isOpen_compl
  refine radial_cut e ⟨src,hz⟩ ?_ ?_
  · intro p hp
    have out : p ∉ F '' OpenTube :=
      fun h => hp.2 (image_mono (show OpenTube ⊆ Tube from
        fun q hq => (show ‖q.2‖ < 1 from hq).le) h)
    change (p ∈ closedBall (0:R3) R ∧ p ∉ F '' OpenTube) ↔ 0 ≤ (c p).2
    rw [and_iff_left out,coord,sub_nonneg,mem_closedBall,dist_zero_right]
  intro p hp
  change (p ∈ ball (0:R3) R ∧ p ∉ F '' Tube) ↔ 0 < (c p).2
  rw [and_iff_left (show p ∉ F '' Tube from hp.2),coord,sub_pos,mem_ball,dist_zero_right]

theorem tube_iff (hi : InjOn F DoubleTube) {p : Domain} (hp : p ∈ OpenDouble)
    {x : R3} (hx : F p = x) :
    (x ∈ F '' Tube ↔ ‖p.2‖ ≤ 1) ∧ (x ∈ F '' OpenTube ↔ ‖p.2‖ < 1) := by
  have same (q : Domain) (hq : ‖q.2‖ ≤ 1) (h : F q = x) : q = p :=
    hi (hq.trans one_lt_two.le) (show ‖p.2‖ < 2 from hp).le (h.trans hx.symm)
  constructor
  · constructor
    · rintro ⟨q,hq,e⟩
      rw [← same q hq e]
      exact hq
    exact fun h => ⟨p,h,hx⟩
  constructor
  · rintro ⟨q,hq,e⟩
    rw [← same q (show ‖q.2‖ < 1 from hq).le e]
    exact hq
  exact fun h => ⟨p,h,hx⟩

theorem inner {z : ↥(exterior F R)} (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (bound : F '' Tube ⊆ ball (0 : R3) R)
    (hz : z.val ∈ F '' Tube) :
    BoundaryChartAt ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ z := by
  obtain ⟨e,src,inv⟩ := tube_inverse cf hi ho
  have mem : z.val ∈ e.source := by
    rw [src]
    exact image_mono (show Tube ⊆ OpenDouble from
      fun p hp => (show ‖p.2‖ ≤ 1 from hp).trans_lt one_lt_two) hz
  have ne : (e z.val).2 ≠ 0 := by
    intro h
    apply z.property.2
    exact ⟨e z.val,by simp [OpenTube,h],(inv _ mem).2⟩
  obtain ⟨c,sc,coord⟩ := tube ne
  let k := (e.trans c).restrOpen _ (show IsOpen (ball (0:R3) R) from isOpen_ball)
  refine radial_cut k ⟨⟨mem,sc⟩,bound hz⟩ ?_ ?_
  · intro p hp
    obtain ⟨m,eq⟩ := inv p hp.1.1
    change (p ∈ closedBall (0:R3) R ∧ p ∉ F '' OpenTube) ↔ 0 ≤ (c (e p)).2
    rw [and_iff_right (ball_subset_closedBall hp.2),(tube_iff hi m eq).2,
      coord,sub_nonneg,not_lt]
  intro p hp
  obtain ⟨m,eq⟩ := inv p hp.1.1
  change (p ∈ ball (0:R3) R ∧ p ∉ F '' Tube) ↔ 0 < (c (e p)).2
  rw [and_iff_right hp.2,(tube_iff hi m eq).1,coord,sub_pos,not_le]

theorem charts (cf : Continuous F) (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R) :
    HasBoundaryCharts ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ := by
  intro z hz
  by_cases h : z.val ∈ F '' Tube
  · exact inner cf hi ho bound h
  have hr : 0 < R := dist_nonneg.trans_lt
    (mem_ball.mp (bound (slope_in F 0 0)))
  exact outer cf hr h hz

end ExteriorBoundary

/-- Every presentation inherits old boundary charts directly from
the given double tube and the bound on the compact tube. -/
theorem Presentation.boundary_charts {F : Domain → R3} {R : ℝ} (P : Presentation F R)
    (cf : Continuous F) (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R) : HasBoundaryCharts P.openPartᶜ := by
  let e := P.emb.toHomeomorph.trans (Homeomorph.setCongr P.image)
  intro p hp
  refine BoundaryChartAt.pullback (e := e.toOpenPartialHomeomorph)
    (D := ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ) (mem_univ _) (fun _ _ => Iff.rfl) ?_
  exact ExteriorBoundary.charts cf hi ho bound _ hp

end
end WeakSakuma
end
end

/-! ## Incidence -/
section

/-!
# Local combinatorics for a terminal level

The cut criterion for connectedness and the mod-two incidence matrix
are used by the boundary and link counts.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function Module
noncomputable section

theorem connected_by_cuts {A : Type*} (R : A → A → Prop) (o : A)
    (cut : ∀ U : Set A, U.Nonempty → Uᶜ.Nonempty → ∃ i ∈ U, ∃ j ∉ U, R i j) :
    ∀ i, Relation.ReflTransGen R o i := by
  intro i
  by_contra h
  obtain ⟨x,hx,y,hy,e⟩ := cut {x | Relation.ReflTransGen R o x} ⟨o,.refl⟩ ⟨i,h⟩
  exact hy (Relation.ReflTransGen.tail hx e)

namespace Skeleton
variable {S : Skeleton}

def sidesOf (S : Skeleton) (t : Fin S.f) : Finset (Fin S.e) := {S.i t,S.j t,S.k t}

def Distinct (S : Skeleton) : Prop :=
  ∀ t, S.i t ≠ S.j t ∧ S.i t ≠ S.k t ∧ S.j t ≠ S.k t

theorem by_sides (h : S.Distinct) (x : Vec S.e) (t : Fin S.f) :
    S.d₁ x t = ∑ a ∈ S.sidesOf t, x a := by
  obtain ⟨a,b,c⟩ := h t
  change x (S.i t) + x (S.j t) + x (S.k t) = _
  simp [sidesOf,a,b,c,add_assoc]

theorem side_bit (h : S.Distinct) (a : Fin S.e) (t : Fin S.f) :
    S.d₁ (atom a) t = if a ∈ S.sidesOf t then 1 else 0 := by
  rw [by_sides h]
  simp [atom,Pi.basisFun_apply,Pi.single_apply]

end Skeleton
end
end WeakSakuma.Terminal
end
end

/-! ## SquarePL -/
section


/-!
# Finite affine formulas in two real variables

The predicate records only a finite list of candidate formulas.
It does not require a choice of cells, or even continuity of the function.
-/

@[expose] public section
namespace WeakSakuma

def FiniteAffine (S : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (c a b : ι → ℝ),
    ∀ x ∈ S, ∃ i, f x = c i + a i * x.1 + b i * x.2

end WeakSakuma

namespace Tame.Poly
open Set WeakSakuma

theorem plane_formula {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : (ℝ × ℝ) →ᵃ[ℝ] E) (x : ℝ × ℝ) :
    a x = a 0 + x.1 • a.linear (1,0) + x.2 • a.linear (0,1) := by
  have h : x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ) = x := by ext <;> simp
  rw [show a x = a.linear x + a 0 from congrFun a.decomp x,
    add_assoc (a 0),← map_smul,← map_smul,← map_add,h,add_comm]

theorem finite_iff {S : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} :
    FiniteAffine S f ↔ Form S f := by
  constructor
  · rintro ⟨J,fin,c,a,b,t⟩
    have w := Writes.ident S id
    exact Writes.select (fun j x => c j + a j * x.1 + b j * x.2)
      (fun j => ((Writes.const S id (c j)).add (w.fst.mul (a j))).add (w.snd.mul (b j))) t
  rintro ⟨A,a,t⟩
  have := a.fintype
  refine ⟨A,inferInstance,fun r => r.val 0,fun r => r.val.linear (1,0),
    fun r => r.val.linear (0,1),?_⟩
  intro i m
  obtain ⟨b,j,e⟩ := t i m
  refine ⟨⟨b,j⟩,?_⟩
  change f i = b 0 + b.linear (1,0) * i.1 + b.linear (0,1) * i.2
  rw [e,id_eq,plane_formula b,smul_eq_mul,smul_eq_mul,mul_comm i.1,mul_comm i.2]

end Tame.Poly
end
end

/-! ## RimInverse -/
section


/-!
# Inverse parameters along the square

The mean of the coordinates reads the parameter on each half.
At the chosen origin the two formulas agree modulo one.
-/
@[expose] public section
namespace WeakSakuma
open Set Metric Tame.Poly

theorem squareRead_form (S : Set (ℝ × ℝ)) : Form S squareRead := by
  have w := Writes.ident S id
  have u := (w.fst.add w.snd).mul (2:ℝ)⁻¹
  have l := ((Writes.const S id (1:ℝ)).sub u).mul (4:ℝ)⁻¹
  have r := ((Writes.const S id (3:ℝ)).add u).mul (4:ℝ)⁻¹
  refine l.either r ?_
  intro x _
  simp only [squareRead,id_eq,inv_mul_eq_div]
  split <;> simp

theorem squareRead_rim {p : ℝ × ℝ} (hp : ‖p‖ = 1) :
    rim (modOne (squareRead p)) = p := by
  obtain ⟨h,e⟩ := squareRead_right hp
  exact (square_apply h).trans e

end WeakSakuma
end
end

/-! ## RimPieces -/
section

/-!
# Affine pieces of the wound square rim

On any compact angle interval only finitely many integer periods occur.
The same argument handles a signed winding and the complementary part
of a boundary arc.
-/

@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {D : Set B} {f : B → ℝ}

theorem frac_mem (t) : Int.fract t ∈ Icc (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem frac_form (p : Form D f) (k : IsCompact D) : Form D (Int.fract ∘ f) := by
  have h : ((fun x => ⌊f x⌋) '' D).Finite := by
    obtain ⟨A,n,w⟩ := p
    have r (a : B →ᵃ[ℝ] ℝ) : ((fun x => ⌊a x⌋) '' D).Finite := by
      have y := (k.image a.continuous_of_finiteDimensional).isBounded
      obtain ⟨b,i⟩ := y.subset_closedBall 0
      apply (finite_Icc ⌊-b⌋ ⌊b⌋).subset
      rintro _ ⟨x,m,rfl⟩
      have j := i (mem_image_of_mem a m)
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at j
      exact ⟨Int.floor_mono j.1,Int.floor_mono j.2⟩
    apply (n.biUnion (fun a _ => r a)).subset
    rintro _ ⟨x,m,rfl⟩
    obtain ⟨a,i,j⟩ := w x m
    exact mem_biUnion i ⟨x,m,by simp [j]⟩
  let P := (fun x => ⌊f x⌋) '' D
  have := h.fintype
  have v : Form D (fun x => (⌊f x⌋ : ℝ)) :=
    Writes.select (fun i : P => fun _ => (i.val : ℝ)) (fun _ => Writes.const _ _ _)
      (fun x m => ⟨⟨_,mem_image_of_mem _ m⟩,rfl⟩)
  exact p.sub v

theorem rim_form (p : Form D f) (k : IsCompact D) :
    Form D (fun x => rim (modOne (f x))) := by
  have t := (frac_form p k).mul 4
  have c := Writes.const D id (1:ℝ)
  have u := c.sub t
  have v := t.sub (Writes.const D id (3:ℝ))
  have a := c.sub u.abs
  have b := c.sub v.abs
  refine ((u.sub a).prod (u.add a)).either ((v.add b).prod (v.sub b)) ?_
  intro x _
  have e : rim (modOne (f x)) = squareParam (Int.fract (f x)) :=
    (congrArg rim (show modOne (Int.fract (f x)) = modOne (f x)
      from AddCircle.coe_fract _).symm).trans (square_apply (frac_mem _))
  exact (le_total (Int.fract (f x)) (1/2)).imp
    (fun h => e.trans (square_upper h)) (fun h => e.trans (square_lower h))

theorem rim_unit : Form (Icc (0:ℝ) 1) (rim ∘ modOne) :=
  rim_form (Writes.ident _ id) isCompact_Icc

end
end Tame.Poly
end
end

/-! ## SquareAnnulus -/
section


/-!
# Piecewise linear direction on a square annulus

On each square level the map adds a clipped copy of each coordinate.
A maximal coordinate reaches an outer side and the other coordinate
moves strictly monotonically. The direction agrees with doubling on
the inner rim and with the identity on the outer rim.
-/
@[expose] public section
namespace Tame.Turnover
open Function
noncomputable section
variable {k h : ℝ}

/-- The same clipped dilation is used on a square and in the cubical shell. -/
def clip (k h t : ℝ) := max (t-h) (min (t+h) (k*t))

theorem clip_back (p : 0 < k) (n : 0 ≤ h) (t : ℝ) : clip k⁻¹ h (clip k h t) = t := by
  by_cases a : k*t ≤ t-h
  · rw [show clip k h t = t-h from max_eq_left ((min_le_right _ _).trans a),clip]
    rw [min_eq_left (by rw [sub_add_cancel,le_inv_mul_iff₀ p]; exact a),sub_add_cancel,
      max_eq_right ((sub_le_self _ n).trans (sub_le_self _ n))]
  by_cases b : t+h ≤ k*t
  · have e : clip k h t = t+h := by
      rw [clip,min_eq_left b,max_eq_right ((sub_le_self _ n).trans (le_add_of_nonneg_right n))]
    rw [e,clip,add_sub_cancel_right,max_eq_left]
    exact (min_le_right _ _).trans ((inv_mul_le_iff₀ p).mpr b)
  rw [show clip k h t = k*t from by
    rw [clip,min_eq_right (le_of_not_ge b),max_eq_right (le_of_not_ge a)]]
  rw [clip,inv_mul_cancel_left₀ p.ne',min_eq_right (sub_le_iff_le_add.mp (not_le.mp a).le),
    max_eq_right (sub_le_iff_le_add.mpr (not_le.mp b).le)]

theorem clip_strict (p : 0 < k) (h : ℝ) : StrictMono (clip k h) :=
  fun _ _ m => max_lt_max (sub_lt_sub_right m _) (min_lt_min (add_lt_add_left m _)
    (mul_lt_mul_of_pos_left m p))

theorem clip_mono (p : 0 < k) (h : ℝ) : Monotone (clip k h) :=
  (clip_strict p h).monotone

theorem clip_abs (p : 0 < k) (n : 0 ≤ h) (t : ℝ) : |clip k h t| = clip k h |t| := by
  have odd : clip k h (-t) = -clip k h t := by
    rw [clip,clip,← min_neg_neg,← max_neg_neg,mul_neg,
      max_min_distrib_left,max_eq_right ((sub_le_self _ n).trans (le_add_of_nonneg_right n)),
      neg_add_eq_sub,neg_sub,neg_add,← sub_eq_add_neg]
  rw [abs_eq_max_neg,← odd,← (clip_mono p h).map_max,abs_eq_max_neg]

def pairClip (k h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (clip k h x.1,clip k h x.2)

theorem pairClip_norm (p : 0 < k) (n : 0 ≤ h) (x : ℝ × ℝ) :
    ‖pairClip k h x‖ = clip k h ‖x‖ := by
  simp only [pairClip,Prod.norm_def,Real.norm_eq_abs,clip_abs p n,(clip_mono p h).map_max]

theorem pairClip_back (p : 0 < k) (n : 0 ≤ h) (x : ℝ × ℝ) :
    pairClip k⁻¹ h (pairClip k h x) = x :=
  Prod.ext (clip_back p n _) (clip_back p n _)

end
end Tame.Turnover

namespace WeakSakuma
open Function Tame.Turnover
noncomputable section

def annDir (x : ℝ × ℝ) := pairClip 2 (1-‖x‖) x

theorem annDir_cont : Continuous annDir := by unfold annDir pairClip clip; fun_prop

theorem annDir_inj {x y : ℝ × ℝ} (e : ‖x‖ = ‖y‖) (h : annDir x = annDir y) : x = y := by
  rw [annDir,annDir,e] at h
  have i := (clip_strict (k:=2) zero_lt_two (1-‖y‖)).injective
  exact Prod.ext (i (Prod.mk.inj h).1) (i (Prod.mk.inj h).2)

theorem ann_boundary {r : ℝ} (a : 1/2 ≤ r) (b : r ≤ 1) : clip 2 (1-r) r = 1 := by
  rw [clip,add_sub_cancel,min_eq_left ((div_le_iff₀' zero_lt_two).mp a),
    max_eq_right ((sub_le_self _ (sub_nonneg.mpr b)).trans b)]

theorem annDir_norm {x : ℝ × ℝ} (a : 1/2 ≤ ‖x‖) (b : ‖x‖ ≤ 1) : ‖annDir x‖ = 1 :=
  (pairClip_norm zero_lt_two (sub_nonneg.mpr b) x).trans (ann_boundary a b)

theorem ann_small {x : ℝ × ℝ} (h : ‖x‖ ≤ 1/2) : annDir x = (2:ℝ) • x := by
  have d : ‖x‖ ≤ 1-‖x‖ := le_sub_iff_add_le.mpr (by
    rw [← two_mul]; exact (le_div_iff₀' zero_lt_two).mp h)
  have q {t : ℝ} (l : ‖t‖ ≤ ‖x‖) : clip 2 (1-‖x‖) t = 2*t := by
    obtain ⟨a,b⟩ := abs_le.mp ((Real.norm_eq_abs t ▸ l).trans d)
    rw [clip,two_mul,min_eq_right (add_le_add_right b _),sub_eq_add_neg,
      max_eq_right (add_le_add_right a _)]
  exact Prod.ext (q (norm_fst_le x)) (q (norm_snd_le x))

theorem annDir_half {x : ℝ × ℝ} (h : ‖x‖ = 1/2) : annDir x = (2:ℝ) • x := ann_small h.le

theorem annDir_one {x : ℝ × ℝ} (h : ‖x‖ = 1) : annDir x = x := by
  simp [annDir,pairClip,h,clip]

end
end WeakSakuma
end
end

/-! ## PLStrip -/
section

/-!
# Finite affine formulas on the square and the rim

Substituting two finite affine coordinates preserves the property. An
affine angle on the unit interval also gives a finite family of formulas
for the coordinates of its image on the rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial
noncomputable section

abbrev Plane := ℝ × ℝ

def slab := {x : Plane | ‖x‖ ≤ 1}

theorem rim_subset_slab : range rim ⊆ slab := by
  rintro _ ⟨s,rfl⟩
  exact (rim_norm s).le

/-- Each of the three coordinates is selected from finite affine data. -/
def Formulas (S : Set Plane) (d : Plane → R3) :=
  FiniteAffine S (fun x => (d x).1) ∧ FiniteAffine S (fun x => (d x).2.1) ∧
  FiniteAffine S (fun x => (d x).2.2)

/-- The input product chart in unwrapped coordinates, restricted to the
unit tube. Continuity and injectivity are separate hypotheses. -/
def ChartCoordinate (g : Domain → ℝ) :=
  ∃ (ι : Type) (_ : Finite ι) (c l a b : ι → ℝ),
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : Plane, ‖y‖ ≤ 1 →
      ∃ i, g (modOne t,y) = c i + l i * t + a i * y.1 + b i * y.2

def ChartFormulas (F : Domain → R3) :=
  ChartCoordinate (fun z => (F z).1) ∧ ChartCoordinate (fun z => (F z).2.1) ∧
    ChartCoordinate (fun z => (F z).2.2)

end
end WeakSakuma

namespace Tame.Poly
open WeakSakuma Set

theorem formulas_iff {S : Set Plane} {f : Plane → R3} : Formulas S f ↔ Form S f := by
  simp only [Formulas,finite_iff]
  exact ⟨fun h => h.1.prod (h.2.1.prod h.2.2),fun h => ⟨h.fst,h.snd.fst,h.snd.snd⟩⟩

end Tame.Poly

namespace Tame.Subdivision
open Set Function WeakSakuma WeakSakuma.Radial Poly
noncomputable section
variable {F : Domain → R3} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {D : Set B} {f g : B → ℝ}

abbrev strip := Icc (0:ℝ) 1 ×ˢ range rim
def WrapPL (F : Domain → R3) := Form strip (fun x => F (modOne x.1,x.2))

def angles (F : Domain → R3) (x : T × T) := F (x.1,rim x.2)

theorem WrapPL.angle (w : WrapPL F) (p : Form D f) (q : Form D g) (k : IsCompact D) :
    Form D (fun x => angles F (modOne (f x),modOne (g x))) := by
  have n := (frac_form p k).prod (rim_form q k)
  exact (Form.comp w n (fun x _ => ⟨frac_mem _,mem_range_self _⟩)).congr
    (fun x _ => by simp [angles,modOne])

end
end Tame.Subdivision
end
end

/-! ## Ambient -/
section

/-! The round circle and coordinate projections in product coordinates. -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

/-- The unit circle in the horizontal plane. -/
def roundCircle : Set R3 := {x | x.1^2 + x.2.1^2 = 1 ∧ x.2.2 = 0}

namespace Ambient

variable {J : R3 → R3} {r : ℝ}

def length (x : R3) := ‖Complex.mk x.1 x.2.1‖

theorem is_round {x : R3} : x ∈ roundCircle ↔ length x = 1 ∧ x.2.2 = 0 := by
  have hs : x.1^2 + x.2.1^2 = length x ^ 2 := by
    rw [length, ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [pow_two]
  have n : 0 ≤ length x := norm_nonneg _
  change x.1 ^ 2 + x.2.1 ^ 2 = 1 ∧ _ ↔ _
  rw [hs]
  exact and_congr_left (fun _ => by constructor <;> intro h <;> nlinarith)

def e₁ : R3 := (1,0,0)
def p₁ : R3 →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
def p₂ : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
def p₃ : R3 →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

theorem pivot₁ {u : R3} (hu : u ≠ 0) :
    ∃ f : R3 →ₗ[ℝ] ℝ, f e₁ = 1 ∧ f u ≠ 0 := by
  by_cases x : u.1 = 0
  · by_cases y : u.2.1 = 0
    · refine ⟨p₁ + p₃,by change (1:ℝ)+0=1; simp,?_⟩
      change u.1 + u.2.2 ≠ 0
      rw [x,zero_add]
      exact fun z => hu (Prod.ext x (Prod.ext y z))
    exact ⟨p₁ + p₂,by change (1:ℝ)+0=1; simp,by change u.1 + u.2.1 ≠ 0; rwa [x,zero_add]⟩
  exact ⟨p₁,rfl,x⟩

end Ambient

end
end WeakSakuma
end
end

/-! ## CorePL -/
section

/-! Square fillings with prescribed boundary and interior. -/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial
noncomputable section

structure SquareFilling (a : T → R3) (U : Set R3) where
  d : Plane → R3
  cont : ContinuousOn d slab
  inj : InjOn d slab
  form : Formulas slab d
  edge : ∀ s, d (rim s) = a s
  inside : ∀ x : Plane, ‖x‖ < 1 → d x ∈ U

theorem SquareFilling.embedding {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    IsClosedEmbedding (slab.restrict D.d) := by
  have eq : slab = Metric.closedBall (0 : Plane) 1 := by
    ext x; simp [slab,Metric.mem_closedBall]
  letI : CompactSpace ↥slab := isCompact_iff_compactSpace.mp (by rw [eq]; exact isCompact_closedBall _ _)
  exact (continuousOn_iff_continuous_restrict.mp D.cont).isClosedEmbedding
    (fun x y h => Subtype.ext (D.inj x.property y.property h))

end
end WeakSakuma
end
end

/-! ## Statement -/
section

/-! Passing from a square filling of the slope to a spanning disk. -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ}

/-- The proper PL disk sought in the exterior, in square coordinates. -/
abbrev SlopeSquare (F : Domain → R3) (m : ℤ) :=
  SquareFilling (slope F m) (F '' Tube)ᶜ

theorem square_model :
    ∃ e : StandardDisk ≃ₜ ↥slab, (∀ s, (e (diskBoundary s)).val = rim s) ∧
      ∀ z, ‖z.val‖ < 1 → ‖(e z).val‖ < 1 := by
  have eq : Metric.closedBall (0 : Plane) 1 = slab := by
    ext x; simp [slab,Metric.mem_closedBall]
  obtain ⟨e,h⟩ := Terminal.HalfSquare.square_disk
  let g := e.trans (Homeomorph.setCongr eq)
  have bg (s) : (g (diskBoundary s)).val = rim s := congrArg Subtype.val (h s)
  refine ⟨g,bg,fun z hz => ?_⟩
  have le : ‖(g z).val‖ ≤ 1 := (g z).property
  apply le.lt_of_ne
  intro he
  have pos : 0 < ‖(g z).val‖ := by linarith
  have same : diskBoundary (angle (g z).val pos) = z := by
    apply g.injective
    apply Subtype.ext
    rw [bg,rim_angle,he,inv_one,one_smul]
  rw [← same,diskBoundary,diskPoint_norm] at hz
  simp at hz

theorem SquareFilling.spans {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    Spans a U := by
  obtain ⟨e,bg,inside⟩ := square_model
  refine ⟨slab.restrict D.d ∘ e,D.embedding.comp e.isClosedEmbedding,fun s => ?_,
    fun z hz => D.inside _ (inside z hz)⟩
  exact (congrArg D.d (bg s)).trans (D.edge s)

end
end WeakSakuma
end
end

/-! ## FiniteCells -/
section

/-!
# Sign-face triangulation in finite-dimensional real normed spaces

A label records both weak signs of each affine test. A point on a test
hyperplane has both signs, so subfaces have larger labels. The order
complex of the realized labels triangulates the compact region. Its
vertices have strictly decreasing tangent dimensions along each chain.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

structure AffineTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : E →ₗ[ℝ] ℝ
  c : ℝ

namespace AffineTest
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def eval (p : AffineTest E) (x : E) : ℝ := p.L x - p.c

theorem eval_cont [FiniteDimensional ℝ E] (p : AffineTest E) : Continuous p.eval :=
  p.L.continuous_of_finiteDimensional.sub continuous_const

theorem eval_mix (p : AffineTest E) (x y : E) {a b : ℝ} (h : a+b = 1) :
    p.eval (a • x + b • y) = a * p.eval x + b * p.eval y := by
  rw [eval,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eval,eval]
  rw [show b = 1 - a by linarith]
  ring

/-- Weak signs at nearby points are weak signs at the limit. -/
theorem weak_near [FiniteDimensional ℝ E] {J : Type} [Finite J]
    (test : J → AffineTest E) (x : E) :
    ∀ᶠ z in 𝓝 x, ∀ j, (0 ≤ (test j).eval z → 0 ≤ (test j).eval x) ∧
      ((test j).eval z ≤ 0 → (test j).eval x ≤ 0) := by
  apply eventually_all.mpr
  intro j
  have c := (test j).eval_cont.continuousAt (x := x)
  rcases lt_trichotomy ((test j).eval x) 0 with h|h|h
  · exact (c.eventually (gt_mem_nhds h)).mono fun _ g =>
      ⟨fun ge => (g.not_ge ge).elim,fun _ => h.le⟩
  · exact Eventually.of_forall fun _ => ⟨fun _ => h.ge,fun _ => h.le⟩
  exact (c.eventually (lt_mem_nhds h)).mono fun _ g =>
    ⟨fun _ => h.le,fun le => (g.not_ge le).elim⟩

end AffineTest

structure FiniteCells (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : Type) [Fintype J] where
  test : J → AffineTest E
  region : Set E
  compact : IsCompact region
  saturated : ∀ x ∈ region, ∀ y : E,
    (∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y) →
    (∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0) → y ∈ region

namespace FiniteCells
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [Fintype J] (A : FiniteCells E J)

def label (x : E) : Set (J × Bool) :=
  {p | if p.2 then 0 ≤ (A.test p.1).eval x else (A.test p.1).eval x ≤ 0}

theorem sub_iff {x y : E} : A.label x ⊆ A.label y ↔
    (∀ i, 0 ≤ (A.test i).eval x → 0 ≤ (A.test i).eval y) ∧
    (∀ i, (A.test i).eval x ≤ 0 → (A.test i).eval y ≤ 0) := by
  constructor
  · exact fun h => ⟨fun i => @h (i,true),fun i => @h (i,false)⟩
  rintro ⟨pos,neg⟩ ⟨i,_|_⟩
  · exact neg i
  exact pos i

abbrev V := ↥(A.label '' A.region)

def center (i : A.V) := i.property.choose

theorem center_mem (i : A.V) : A.center i ∈ A.region := i.property.choose_spec.1
@[simp] theorem center_label (i : A.V) : A.label (A.center i) = i.val := i.property.choose_spec.2

theorem face_mem {i : A.V} {y : E} (h : i.val ⊆ A.label y) : y ∈ A.region := by
  rw [← A.center_label i] at h
  exact A.saturated _ (A.center_mem i) y ((A.sub_iff).mp h).1 ((A.sub_iff).mp h).2

noncomputable instance vertices : Fintype A.V := by
  classical
  exact Fintype.ofFinite _

def Coords (u : A.V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
    ∀ i j, u i ≠ 0 → u j ≠ 0 → i.val ⊆ j.val ∨ j.val ⊆ i.val

def K : Tower.Complex A.V where
  points := {u | A.Coords u}
  nonneg _ h := h.1
  total _ h := h.2.1
  face _ h _ n t f := ⟨n,t,fun i j a b => h.2.2 i j (mt (f i) a) (mt (f j) b)⟩

open scoped Classical in
theorem vertex_coords (i : A.V) : A.Coords (Tower.Complex.vertex i) := by
  refine ⟨Tower.Complex.vertex_nonneg _,Tower.Complex.vertex_mass _,?_⟩
  intro j k hj hk
  have nz (a) (h : Tower.Complex.vertex i a ≠ 0) : a = i := by_contra (fun ne => h (ite_eq_right ne))
  rw [nz j hj,nz k hk]
  exact Or.inl Subset.rfl

def point (u : A.V → ℝ) : E := ∑ i, u i • A.center i

/-! ## Uniqueness of barycentric coordinates -/

theorem eval_point {u : A.V → ℝ} (h : A.Coords u) (p : AffineTest E) :
    p.eval (A.point u) = ∑ i, u i * p.eval (A.center i) := by
  simp only [point,AffineTest.eval,map_sum,map_smul,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,h.2.1,one_mul]

theorem first_coord {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  let S := {i : A.V | u i ≠ 0}
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.2.1.trans_ne one_ne_zero)
  have ne : S.Nonempty := ⟨j,hj⟩
  obtain ⟨i,hi,minimal⟩ := Set.Finite.exists_minimalFor (fun i : A.V => i.val) S
    (Set.toFinite S) ne
  exact ⟨i,hi,fun j hj => (h.2.2 i j hi hj).elim id (minimal hj)⟩

theorem point_label {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ A.label (A.point u) = i.val ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  obtain ⟨i,hi,first⟩ := A.first_coord h
  have pos : 0 < u i := lt_of_le_of_ne (h.1 i) hi.symm
  have le (j) (hj : u j ≠ 0) : A.label (A.center i) ⊆ A.label (A.center j) := by
    simpa only [A.center_label] using first j hj
  have up (p) (hp : 0 ≤ (A.test p).eval (A.center i)) (j) :
      0 ≤ u j * (A.test p).eval (A.center j) := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonneg (h.1 j) (((A.sub_iff).mp (le j hj)).1 p hp)
  have down (p) (hp : (A.test p).eval (A.center i) ≤ 0) (j) :
      u j * (A.test p).eval (A.center j) ≤ 0 := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonpos_of_nonneg_of_nonpos (h.1 j) (((A.sub_iff).mp (le j hj)).2 p hp)
  refine ⟨i,hi,?_,first⟩
  rw [← A.center_label i]
  apply Set.Subset.antisymm
  · apply A.sub_iff.mpr
    constructor
    · intro p hp
      by_contra! bad
      rw [A.eval_point h] at hp
      exact (Finset.sum_neg' (s := Finset.univ) (fun j _ => down p bad.le j)
        ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg pos bad⟩).not_ge hp
    intro p hp
    by_contra! bad
    rw [A.eval_point h] at hp
    exact (Finset.sum_pos' (s := Finset.univ) (fun j _ => up p bad.le j)
      ⟨i,Finset.mem_univ _,mul_pos pos bad⟩).not_ge hp
  apply A.sub_iff.mpr
  constructor
  · intro p hp
    rw [A.eval_point h]
    exact Finset.sum_nonneg fun j _ => up p hp j
  intro p hp
  rw [A.eval_point h]
  exact Finset.sum_nonpos fun j _ => down p hp j

theorem point_in_region {u : A.V → ℝ} (h : A.Coords u) : A.point u ∈ A.region := by
  obtain ⟨i,_,m,_⟩ := A.point_label h
  exact A.face_mem (i := i) m.symm.subset

theorem point_continuous : Continuous A.point :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem inj : Set.InjOn A.point A.K.points := by
  let e : ↥A.K.points → E := A.point ∘ Subtype.val
  have dis (z : ↥A.K.points × ↥A.K.points) (hz : z ∈ Position.separated A.K) :
      e z.1 ≠ e z.2 := by
    intro eq
    obtain ⟨i,hi,il,_⟩ := A.point_label (u := z.1.val) z.1.property
    obtain ⟨j,hj,jl,_⟩ := A.point_label (u := z.2.val) z.2.property
    have ij : i = j := Subtype.ext (il.symm.trans ((congrArg A.label eq).trans jl))
    subst j
    exact (hz i).elim hi hj
  have inj : Injective e := Position.injective_of_separated (q := id)
    injective_id.IsLocallyInjective (A.point_continuous.comp continuous_subtype_val)
    (p := A.center) (fun _ => rfl) dis
  exact fun x hx y hy eq => congrArg Subtype.val (inj (show e ⟨x,hx⟩ = e ⟨y,hy⟩ from eq))

/-! ## Radial descent to successively larger sign labels -/

theorem labels_near (x : E) : ∀ᶠ z in 𝓝 x, A.label z ⊆ A.label x :=
  (AffineTest.weak_near A.test x).mono fun _ h =>
    A.sub_iff.mpr ⟨fun i => (h i).1,fun i => (h i).2⟩

/-- Locus of a fixed list of weak signs. -/
theorem closed_constraints (I : Set (J × Bool)) :
    IsClosed {x | I ⊆ A.label x} :=
  isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (A.labels_near x).mono fun _ h g => hx (g.trans h))

/-- An existing inclusion reverses if no new test vanishes. -/
theorem reverse_of_active {x y : E} (h : A.label x ⊆ A.label y)
    (same : ∀ k, (A.test k).eval y = 0 → (A.test k).eval x = 0) :
    A.label y ⊆ A.label x := by
  obtain ⟨pos,neg⟩ := A.sub_iff.mp h
  apply A.sub_iff.mpr
  constructor
  · intro k hk
    by_contra! lt
    exact lt.ne (same k ((neg k lt.le).antisymm hk))
  intro k hk
  by_contra! lt
  exact lt.ne' (same k (hk.antisymm (pos k lt.le)))

open AffineMap

/-- A compact parametric face for the portion of the ray past x. -/
theorem compact_ray {x c : E} (hx : x ∈ A.region) (ne : x ≠ c) :
    IsCompact {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (lineMap c x t)} := by
  have comp := A.compact.of_isClosed_subset (A.closed_constraints (A.label x))
    fun y h => A.saturated _ hx y (A.sub_iff.mp h).1 (A.sub_iff.mp h).2
  have emb : IsClosedEmbedding (lineMap c x : ℝ →ᵃ[ℝ] E) := by
    simp_rw [show ⇑(lineMap c x : ℝ →ᵃ[ℝ] E) = fun t => t • (x-c) + c from
      funext fun _ => lineMap_apply_module' _ _ _]
    exact (Homeomorph.addRight c).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left (𝕜 := ℝ) (sub_ne_zero.mpr ne))
  exact (emb.isCompact_preimage comp).inter_left isClosed_Ici

/-- In a continuous family only the tests vanishing at the base point
need checking. Strict signs persist in a common neighborhood. -/
theorem signs_near {α : Type*} [TopologicalSpace α] {a : α} {g : α → E}
    (c : Continuous g) (zero : ∀ j, (A.test j).eval (g a) = 0 → ∀ y, (A.test j).eval (g y) = 0) :
    ∀ᶠ y in 𝓝 a, A.label (g a) ⊆ A.label (g y) := by
  exact (c.continuousAt.eventually (A.labels_near (g a))).mono fun y h =>
    A.reverse_of_active h (fun j e => zero j e y)

/-- Radial descent in one closed face. -/
theorem larger_label {x c : E} (hx : x ∈ A.region) (ne : x ≠ c)
    (hc : A.label x = A.label c) :
    ∃ y ∈ A.region, A.label x ⊂ A.label y ∧
      ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (1-a) • c + a • y = x := by
  have one : (1:ℝ) ∈ {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (lineMap c x t)} := by
    simp
  obtain ⟨t,⟨ht,h⟩,largest⟩ := (A.compact_ray hx ne).exists_isGreatest ⟨1,one⟩
  have sub := A.sub_iff.mp h
  refine ⟨_,A.saturated _ hx _ sub.1 sub.2,ssubset_iff_subset_ne.mpr ⟨h,?_⟩,?_⟩
  · intro same
    have near : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
    have keeps : ∀ᶠ s : ℝ in 𝓝 t, A.label x ⊆ A.label (lineMap c x s) := by
      nth_rw 1 [same]
      apply A.signs_near (g := lineMap c x) lineMap_continuous
      intro j e s
      obtain ⟨pos,neg⟩ := A.sub_iff.mp same.symm.subset
      have zx := (neg j e.le).antisymm (pos j e.ge)
      obtain ⟨pos,neg⟩ := A.sub_iff.mp hc.subset
      have zc := (neg j zx.le).antisymm (pos j zx.ge)
      rw [lineMap_apply_module,AffineTest.eval_mix _ _ _ (sub_add_cancel _ _),zc,zx]
      simp
    obtain ⟨s,ts,hs⟩ := (near.and (keeps.filter_mono nhdsWithin_le_nhds)).exists
    exact ts.not_ge (largest (show s ∈ _ from ⟨ht.trans ts.le,hs⟩))
  have pos := zero_lt_one.trans_le ht
  refine ⟨t⁻¹,inv_pos.mpr pos,inv_le_one_of_one_le₀ ht,?_⟩
  rw [← lineMap_apply_module,lineMap_lineMap_right,inv_mul_cancel₀ pos.ne',lineMap_apply_one]

/-- Extend barycentric coordinates by the least label in a chain. -/
theorem join_center (i : A.V) {u : A.V → ℝ} (hu : A.Coords u)
    (sub : ∀ j, u j ≠ 0 → i.val ⊆ j.val)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ v : A.V → ℝ, A.Coords v ∧ A.point v = (1-a) • A.center i + a • A.point u ∧
      ∀ j, v j ≠ 0 → i.val ⊆ j.val := by
  classical
  let v : A.V → ℝ := fun j => (if j = i then 1-a else 0) + a*u j
  have nz (j) (hv : v j ≠ 0) : j = i ∨ u j ≠ 0 := by
    by_cases he : j = i
    · exact Or.inl he
    exact Or.inr (fun h => hv (by simp [v,he,h]))
  have vs (j) (h : v j ≠ 0) : i.val ⊆ j.val := by
    rcases nz _ h with rfl|e
    · exact Subset.rfl
    exact sub _ e
  refine ⟨v,⟨fun j => ?_,?_,?_⟩,?_,vs⟩
  · refine add_nonneg ?_ (mul_nonneg ha (hu.1 j))
    split
    · exact sub_nonneg.mpr ha'
    exact le_rfl
  · simp only [v,Finset.sum_add_distrib,Fintype.sum_ite_eq',← Finset.mul_sum,hu.2.1,
      mul_one,sub_add_cancel]
  · intro j k hj hk
    rcases nz _ hj with rfl|h
    · exact .inl (vs _ hk)
    rcases nz _ hk with rfl|e
    · exact .inr (vs _ hj)
    exact hu.2.2 j k h e
  simp only [point,v,add_smul,mul_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
    Fintype.sum_ite_eq',Finset.smul_sum]

/-- Every point of the arrangement has coordinates supported on a
chain of labels, each of which contains the point's own sign label. -/
theorem surj (x : E) (hx : x ∈ A.region) :
    ∃ u : A.V → ℝ, A.Coords u ∧ A.point u = x ∧ ∀ j, u j ≠ 0 → A.label x ⊆ j.val := by
  classical
  generalize eq : A.label x = n
  induction n using WellFoundedGT.induction generalizing x with
  | _ n ih =>
    subst n
    let i : A.V := ⟨A.label x,x,hx,rfl⟩
    by_cases e : x = A.center i
    · refine ⟨_,A.vertex_coords i,?_,?_⟩
      · simpa only [point,Tower.Complex.vertex,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq']
          using e.symm
      intro j hj
      rw [show j = i from by_contra (fun he => hj (ite_eq_right he))]
    have hc : A.label x = A.label (A.center i) := (A.center_label i).symm
    obtain ⟨y,hy,hlt,a,ha,ha',mix⟩ := A.larger_label hx e hc
    obtain ⟨u,hu,p,s⟩ := ih _ hlt y hy rfl
    obtain ⟨v,hv,g,t⟩ := A.join_center i hu
      (fun j h => hlt.1.trans (s j h)) ha.le ha'
    rw [p,mix] at g
    exact ⟨v,hv,g,t⟩

/-! ## Face dimensions -/

/-- Directions parallel to all the planes containing the face. -/
def tangent (i : A.V) : Submodule ℝ E :=
  ⨅ k : {k : J // (A.test k).eval (A.center i) = 0}, (A.test k.val).L.ker

theorem mem_tangent {i : A.V} {x : E} :
    x ∈ A.tangent i ↔ ∀ k, (A.test k).eval (A.center i) = 0 → (A.test k).L x = 0 := by
  simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

theorem active_mono {i j : A.V} (h : i.val ⊆ j.val) (k : J)
    (e : (A.test k).eval (A.center i) = 0) : (A.test k).eval (A.center j) = 0 := by
  rw [← A.center_label i,← A.center_label j] at h
  obtain ⟨pos,neg⟩ := A.sub_iff.mp h
  exact (neg k e.le).antisymm (pos k e.ge)

theorem tangent_le {i j : A.V} (h : i.val ⊆ j.val) : A.tangent j ≤ A.tangent i :=
  fun _ hv => A.mem_tangent.mpr fun k e => A.mem_tangent.mp hv k (A.active_mono h k e)

theorem center_sub_mem {i j : A.V} (h : i.val ⊆ j.val) :
    A.center i - A.center j ∈ A.tangent i := by
  apply A.mem_tangent.mpr
  intro k e
  rw [map_sub,sub_eq_zero]
  exact (sub_eq_zero.mp e).trans (sub_eq_zero.mp (A.active_mono h k e)).symm

theorem tangent_lt {i j : A.V} (h : i.val ⊂ j.val) : A.tangent j < A.tangent i := by
  refine lt_of_le_not_ge (A.tangent_le h.1) fun bad => ?_
  apply h.2
  rw [← A.center_label j,← A.center_label i]
  apply A.reverse_of_active (by rw [A.center_label,A.center_label]; exact h.1)
  intro k ej
  have e := A.mem_tangent.mp (bad (A.center_sub_mem h.1)) k ej
  rw [map_sub,sub_eq_zero] at e
  exact sub_eq_zero.mpr (e.trans (sub_eq_zero.mp ej))

def rank (i : A.V) := Module.finrank ℝ (A.tangent i)

theorem rank_drop {i j : A.V} (h : i.val ⊂ j.val) : A.rank j < A.rank i :=
  Submodule.finrank_lt_finrank_of_lt (A.tangent_lt h)

theorem rank_inj {i j : A.V} (h : i.val ⊆ j.val ∨ j.val ⊆ i.val)
    (e : A.rank i = A.rank j) : i = j := by
  by_contra ne
  have nv : i.val ≠ j.val := fun v => ne (Subtype.ext v)
  rcases h with l|r
  · exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨l,nv⟩)).ne e.symm
  exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨r,nv.symm⟩)).ne e

/-! ## Realization as an embedded complex -/

def realize : ↥A.K.points → E := A.point ∘ Subtype.val

theorem realize_embedding : IsEmbedding A.realize := by
  let : CompactSpace ↥A.K.points := isCompact_iff_compactSpace.mp A.K.compact
  have c : Continuous A.realize := A.point_continuous.comp continuous_subtype_val
  exact (c.isClosedEmbedding (fun x y h => Subtype.ext (A.inj x.property y.property h))).isEmbedding

theorem realize_range : range A.realize = A.region := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact A.point_in_region x.property
  intro y hy
  obtain ⟨p,hp,eq,_⟩ := A.surj y hy
  exact ⟨⟨p,hp⟩,eq⟩

end FiniteCells
end
end WeakSakuma
end
end

/-! ## PlaneTest -/
section

/-!
# Oriented affine planes and finite point avoidance
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section

structure PlaneTest extends AffineTest R3 where
  ne : L ≠ 0

namespace PlaneTest
theorem dense (p : PlaneTest) : Dense {x : R3 | p.eval x ≠ 0} := by
  have op := p.L.isOpenMap_of_finiteDimensional (LinearMap.surjective_iff_ne_zero.mpr p.ne)
  exact ((dense_compl_singleton p.c).preimage op).mono fun _ h => sub_ne_zero.mpr h

theorem avoid {S : Set PlaneTest} (h : S.Finite) :
    Dense {x : R3 | ∀ p ∈ S, p.eval x ≠ 0} := by
  have all := dense_biInter_of_isOpen (f := fun p : PlaneTest => {x : R3 | p.eval x ≠ 0})
    (fun p _ => isOpen_ne_fun (f := p.eval) p.eval_cont (continuous_const (y := 0))) h.countable (fun p _ => p.dense)
  exact all.mono fun _ m => mem_iInter₂.mp m

end PlaneTest
end
end WeakSakuma
end
end

/-! ## FlatCover -/
section

/-!
# Containment in finitely many affine subspaces

The definition refers only to the image. No linear parametrization,
face structure or triangulation is required.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FiniteHulls (M : Set E) (k : ℕ) : Prop :=
  ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite ∧ s.ncard ≤ k) ∧
    M = ⋃ s ∈ S, convexHull ℝ s

def FlatCover (S : Set E) (n : ℕ) : Prop :=
  ∃ A : Set (AffineSubspace ℝ E), A.Finite ∧
    (∀ a ∈ A, Module.finrank ℝ a.direction ≤ n) ∧ ∀ x ∈ S, ∃ a ∈ A, x ∈ a

theorem FiniteHulls.flat_cover {S : Set E} {n : ℕ} (h : FiniteHulls S (n+1)) :
    FlatCover S n := by
  obtain ⟨A,fin,bound,rfl⟩ := h
  let Z := {s ∈ A | s.Nonempty}
  refine ⟨affineSpan ℝ '' Z,(fin.subset (show Z ⊆ A from fun _ p => p.1)).image _,?_,?_⟩
  · rintro _ ⟨s,⟨hs,ne⟩,rfl⟩
    obtain ⟨f,le⟩ := bound _ hs
    let := f.fintype
    let := ne.to_subtype
    have k := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : s → E)
    rw [Subtype.range_val,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at k
    rw [direction_affineSpan]
    exact Nat.le_of_succ_le_succ (k.trans le)
  intro x hx
  obtain ⟨s,hs,m⟩ := mem_iUnion₂.mp hx
  exact ⟨_,⟨s,⟨hs,convexHull_nonempty_iff.mp ⟨_,m⟩⟩,rfl⟩,convexHull_subset_affineSpan _ m⟩

/-- A finite choice of affine maps carries a flat cover to one
of the same dimension bound, even in a larger target space. -/
theorem FlatCover.select_affine [FiniteDimensional ℝ E] {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : X → E} {v : X → Y} {S : Set X} {n : ℕ} (flat : FlatCover (u '' S) n)
    (w : Tame.Poly.Writes S u v) : FlatCover (v '' S) n := by
  obtain ⟨T,fin,dim,cover⟩ := flat
  obtain ⟨A,fa,sel⟩ := w
  let M (a : E →ᵃ[ℝ] Y) (s : AffineSubspace ℝ E) := s.map a
  refine ⟨image2 M A T,fa.image2 M fin,?_,?_⟩
  · rintro _ ⟨a,_,s,hs,rfl⟩
    unfold M
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans (dim s hs)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨s,hs,m⟩ := cover _ (mem_image_of_mem u hp)
  obtain ⟨a,ha,e⟩ := sel p hp
  exact ⟨M a s,⟨a,ha,s,hs,rfl⟩,AffineSubspace.mem_map.mpr ⟨u p,m,e.symm⟩⟩

/-- Away from the finitely many frontiers, membership in every
closed set of the family persists locally. -/
theorem dense_stable {X I : Type} [TopologicalSpace X] [BaireSpace X] [Finite I] {T : I → Set X}
    (closed : ∀ i, IsClosed (T i)) :
    Dense {x | ∀ i, x ∈ T i → T i ∈ 𝓝 x} := by
  have d : Dense (⋂ i, (frontier (T i))ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
      (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (closed i)))
  refine d.mono fun x hx i h => mem_interior_iff_mem_nhds.mp ?_
  exact by_contra fun n => mem_iInter.mp hx i ⟨subset_closure h,n⟩

/-- If a finite union of flats covers an affine patch, one preimage
contains an open set. Its affine span is then the full domain. -/
theorem FlatCover.rank [FiniteDimensional ℝ E] {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {M : Set E} {k : ℕ} (poly : FlatCover M k) (x : E)
    (L : U →ₗ[ℝ] E) (inj : Injective L)
    (near : ∀ᶠ y in 𝓝 (0 : U), x + L y ∈ M) : Module.finrank ℝ U ≤ k := by
  obtain ⟨S,fin,bound,cover⟩ := poly
  let := fin.fintype
  let := FiniteDimensional.of_injective L inj
  let f : U →ᵃ[ℝ] E := ⟨fun y => x + L y,L,fun _ _ => by
    simp only [vadd_eq_add,map_add]; abel⟩
  let T := fun s : S => f ⁻¹' (s.val : Set E)
  have closed (s : S) : IsClosed (T s) :=
    s.val.isClosed_of_finiteDimensional.preimage f.continuous_of_finiteDimensional
  obtain ⟨y,hy,good⟩ := (dense_stable closed).inter_nhds_nonempty near
  obtain ⟨s,hs,mem⟩ := cover _ good
  have op := mem_interior_iff_mem_nhds.mpr (hy ⟨s,hs⟩ mem)
  have eq : s.comap f = ⊤ := by
    apply top_unique
    rw [← isOpen_interior.affineSpan_eq_top ⟨_,op⟩]
    exact affineSpan_le.mpr interior_subset
  have dir := AffineSubspace.direction_comap_le f s
  rw [eq,AffineSubspace.direction_top] at dir
  have h := Submodule.finrank_mono (LinearMap.range_le_iff_comap.mpr
    (top_unique dir : s.direction.comap L = ⊤))
  rw [LinearMap.finrank_range_of_inj inj] at h
  exact h.trans (bound _ hs)

end
end WeakSakuma
end
end

/-! ## CellDimension -/
section

/-!
# Dimension bounds for unions of convex hulls in an affine arrangement

A neighborhood in the tangent space belongs to any marked region
containing the face. Apply the rank bound for a finite cover by flats,
then count distinct ranks along the supporting chain.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace FiniteCells
variable [FiniteDimensional ℝ E] {J : Type} [Fintype J] (A : FiniteCells E J)

theorem point_marked_iff {M : Set E}
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) :
    A.point u ∈ M ↔ ∀ i, u i ≠ 0 → A.center i ∈ M := by
  obtain ⟨i,hi,h,s⟩ := A.point_label hu
  constructor
  · intro p j hj
    exact sat _ p _ (by rw [h,A.center_label]; exact s j hj)
  exact fun c => sat _ (c i hi) _ (by rw [h,A.center_label])

theorem tangent_signs (i : A.V) :
    ∀ᶠ v in 𝓝 (0 : A.tangent i), A.label (A.center i) ⊆ A.label (A.center i + v.val) := by
  let g := fun v : A.tangent i => A.center i + v.val
  have z : g 0 = A.center i := by simp [g]
  change ∀ᶠ v in 𝓝 (0 : A.tangent i), A.label (A.center i) ⊆ A.label (g v)
  rw [← z]
  apply A.signs_near (g := g) (continuous_const.add continuous_subtype_val)
  intro j e v
  rw [z] at e
  unfold g AffineTest.eval
  rw [map_add,A.mem_tangent.mp v.property j e,add_zero]
  exact e

theorem rank_dim {k : ℕ} {u : A.V → ℝ} (hu : A.Coords u)
    (bound : ∀ i, u i ≠ 0 → A.rank i < k) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ k := by
  have inj : InjOn A.rank {i | u i ≠ 0} := fun i hi j hj => A.rank_inj (hu.2.2 i j hi hj)
  have sub (i) (hi : u i ≠ 0) : A.rank i ∈ (↑(Finset.range k) : Set ℕ) :=
    Finset.mem_range.mpr (bound i hi)
  exact (Set.ncard_le_ncard_of_injOn A.rank sub inj).trans_eq (by rw [Set.ncard_coe_finset,Finset.card_range])

theorem cover_dim {M : Set E} {k : ℕ} (poly : FlatCover M k)
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) (p : A.point u ∈ M) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ k + 1 := by
  apply A.rank_dim hu
  intro i hi
  exact Nat.lt_succ_of_le (poly.rank (A.center i) (A.tangent i).subtype Subtype.val_injective
    ((A.tangent_signs i).mono fun _ h => sat _ ((A.point_marked_iff sat hu).mp p i hi) _ h))

theorem flat_dim {k : ℕ} (h : FlatCover A.region k) (x : A.V → ℝ)
    (hx : x ∈ A.K.points) : ({i | x i ≠ 0} : Set A.V).ncard ≤ k + 1 := by
  have sat : ∀ y ∈ A.region, ∀ z, A.label y ⊆ A.label z → z ∈ A.region :=
    fun y hy z s => A.saturated y hy z (A.sub_iff.mp s).1 (A.sub_iff.mp s).2
  exact A.cover_dim h sat hx (A.point_in_region hx)

end FiniteCells
end
end WeakSakuma
end
end

/-! ## Arrangement -/
section

/-! # The sign-face triangulation in three-space -/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

theorem dim (u : A.V → ℝ) (hu : u ∈ A.K.points) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ 4 := by
  apply A.rank_dim hu
  intro i _
  have n : Module.finrank ℝ R3 = 3 := by norm_num [R3]
  exact Nat.lt_succ_of_le ((A.tangent i).finrank_le.trans_eq n)

end
end WeakSakuma.FiniteCells
end
end

/-! ## ArrFrontier -/
section

/-!
# The boundary is a full subcomplex of the sign-face triangulation

The directions from an interior point y toward points x satisfying
label x ⊆ label y retain the signs of x until they reach y. Thus the
entire open star of the face of y lies in the region. This proves
downward closure of the frontier and identifies it by its vertices.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Function Filter
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

theorem interior_star {x y : R3} (inside : y ∈ interior A.region)
    (sub : A.label x ⊆ A.label y) : x ∈ A.region := by
  let f := fun t : ℝ => (1-t) • y + t • x
  have c : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ A.region :=
    c.continuousWithinAt (mem_interior_iff_mem_nhds.mp (by simpa [f] using inside))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,h,lo,hi⟩ := (near.and (pos.and small)).exists
  have ge := A.sub_iff.mp sub
  have eq (j) : (A.test j).eval (f t) =
      (1-t)*(A.test j).eval y + t*(A.test j).eval x :=
    (A.test j).eval_mix _ _ (by ring)
  apply A.saturated _ h
  · intro j p
    rw [eq] at p
    by_contra! n
    have q := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) (ge.2 j n.le)
    exact (add_neg_of_nonpos_of_neg q (mul_neg_of_pos_of_neg lo n)).not_ge p
  intro j p
  rw [eq] at p
  by_contra! n
  have q := mul_nonneg (sub_nonneg.mpr hi.le) (ge.1 j n.le)
  exact (add_pos_of_nonneg_of_pos q (mul_pos lo n)).not_ge p

theorem interior_of_sub {x y : R3} (inside : y ∈ interior A.region)
    (sub : A.label x ⊆ A.label y) : x ∈ interior A.region :=
  mem_interior_iff_mem_nhds.mpr ((A.labels_near x).mono
    (fun _ h => A.interior_star inside (h.trans sub)))

theorem boundary_faces (x y : ↥A.K.points)
    (hx : A.point x.val ∉ interior A.region)
    (sub : ∀ i, x.val i = 0 → y.val i = 0) :
    A.point y.val ∉ interior A.region := by
  have sat : ∀ x ∈ (interior A.region)ᶜ, ∀ y, A.label x ⊆ A.label y → y ∈ (interior A.region)ᶜ :=
    fun _ n _ h b => n (A.interior_of_sub b h)
  exact (A.point_marked_iff sat y.property).mpr fun j hj =>
    (A.point_marked_iff sat x.property).mp hx j (mt (sub j) hj)

end
end WeakSakuma.FiniteCells
end
end

/-! ## EdgeView -/
section

/-!
# Looking along an edge of the affine arrangement
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

def vec (i w : A.V) := A.center w - A.center i
def mid (i w : A.V) := (1/2:ℝ) • (A.center i + A.center w)
def dir (i : A.V) (q : R3 →ₗ[ℝ] Plane) (p : A.V → ℝ) :=
  q (A.point p - (∑ j, p j) • A.center i)

end
end WeakSakuma.FiniteCells
end
end

/-! ## ArrRayInj -/
section

/-!
# Transverse projection of an edge link

A point of the cone over the link gives a ray near the midpoint of the edge.
If two rays project to the same transverse vector, sliding one along the edge
makes them coincide. Uniqueness of barycentric coordinates then identifies
the two cone points.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Function Filter Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

theorem restore_point [DecidableEq A.V] (i w : A.V) (a : ℝ) (p : A.V → ℝ) :
    A.point (restore w i a p) =
      A.center i + a • A.vec i w + (A.point p - (∑ j, p j) • A.center i) := by
  simp only [point,restore,vec,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  module

theorem restore_formula [DecidableEq A.V] (i w : A.V) (s t : ℝ) (p : A.V → ℝ) :
    A.point (restore w i (1/2+t*s) (t • p)) =
      A.mid i w + t • (s • A.vec i w + (A.point p - (∑ j, p j) • A.center i)) := by
  have T : A.point (t • p) = t • A.point p := by simp [point,Finset.smul_sum,mul_smul]
  have S : ∑ j, (t • p) j = t * (∑ j, p j) := by simp [Finset.mul_sum]
  rw [A.restore_point,T,S,mid]
  unfold vec
  module

private theorem swap_cone {i w : A.V} {p : A.V → ℝ} (hp : p ∈ cone A.K i w) :
    p ∈ cone A.K w i := by
  obtain ⟨e,f,n,y,h⟩ := hp
  exact ⟨f,e,n,y,fun v => (h v).trans (by tauto)⟩

theorem restore_near [DecidableEq A.V] {i w : A.V} (ne : i ≠ w) {p : A.V → ℝ}
    (hp : p ∈ cone A.K i w) (s : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, restore w i (1/2+t*s) (t • p) ∈ A.K.points ∧
      showsFace i w p (restore w i (1/2+t*s) (t • p)) := by
  have c : Continuous (fun t : ℝ => 1/2+t*s) := by fun_prop
  have d : Continuous (fun t : ℝ => 1-(1/2+t*s)-t*∑ j,p j) := by fun_prop
  have good : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1/2+t*s ∧ 0 < 1-(1/2+t*s)-t*∑ j,p j :=
    (continuousAt_const.eventually_lt c.continuousAt (by norm_num)).and
      (continuousAt_const.eventually_lt d.continuousAt (by norm_num))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,good.filter_mono nhdsWithin_le_nhds] with t ht g
  have hw : 0 < restore w i (1/2+t*s) (t • p) w := by
    simpa [restore,ne.symm,hp.2.1] using g.1
  have hi : 0 < restore w i (1/2+t*s) (t • p) i := by
    simpa [restore,ne,hp.1,Finset.mul_sum] using g.2
  refine ⟨restore_mem w i _ (⟨t • p,cone_smul _ (A.swap_cone hp) t ht⟩ :
    ↥(cone A.K w i)) hw hi, ?_⟩
  intro z
  by_cases u : z = i
  · subst z
    exact iff_of_false hi.ne' (by simp)
  by_cases v : z = w
  · subst z
    exact iff_of_false hw.ne' (by simp)
  simp [restore,u,v,ht.ne']

theorem dir_inj {i w : A.V} {q : R3 →ₗ[ℝ] Plane} (ne : i ≠ w)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w) :
    Set.InjOn (A.dir i q) (cone A.K i w) := by
  classical
  intro p hp r hr e
  unfold dir at e
  obtain ⟨s,hs⟩ := (ker (_ - _)).mp ((map_sub q _ _).trans (sub_eq_zero.mpr e))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,⟨ep,_⟩,⟨er,_⟩⟩ :=
    (pos.and ((A.restore_near ne hp 0).and (A.restore_near ne hr s))).exists
  have same := A.inj ep er (by
    rw [A.restore_formula,A.restore_formula,zero_smul,zero_add,sub_eq_iff_eq_add.mp hs])
  have h₁ := forget_restore w i (1/2+t*0) (⟨t • p,cone_smul _ (A.swap_cone hp) t ht⟩ :
    ↥(cone A.K w i))
  have h₂ := forget_restore w i (1/2+t*s) (⟨t • r,cone_smul _ (A.swap_cone hr) t ht⟩ :
    ↥(cone A.K w i))
  exact smul_right_injective (A.V → ℝ) ht.ne'
    (h₁.symm.trans ((congrArg (forget w i) same).trans h₂))

end
end WeakSakuma.FiniteCells
end
end

/-! ## NormalDir -/
section

/-!
# Compactness of the normalized link and projection to transverse rays

Joining the normalized point to both ends of the edge with equal
weights gives a closed membership test. A homogeneous injection on
the cone is injective after radial normalization on this compact link.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Function Topology Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

open scoped Classical in
def edgeThird (i w : A.V) (p : A.V → ℝ) (j : A.V) : ℝ :=
  p j / 3 + (if j = i then 1 / 3 else 0) + (if j = w then 1 / 3 else 0)

theorem edgeThird_cont (i w : A.V) : Continuous (A.edgeThird i w) := by
  refine continuous_pi fun j => ?_
  unfold edgeThird
  fun_prop

variable {i w : A.V} {p : A.V → ℝ}

theorem edgeThird_support (hp : p ∈ A.K.points) : showsFace i w p (A.edgeThird i w p) := by
  classical
  intro j
  have pos := A.K.nonneg _ hp j
  by_cases hi : j = i
  · subst j
    simp [edgeThird]
    split <;> linarith
  by_cases hw : j = w
  · subst j
    simp [edgeThird,hi]
    linarith
  simp [edgeThird,hi,hw]

theorem normalized_mem (hp : p ∈ Frontier.normalized A.K i w) : p ∈ A.K.points := by
  obtain ⟨y,hy⟩ := hp.1.2.2.2
  exact A.K.face _ y.property _ hp.1.2.2.1 hp.2 (fun j h => ((hy j).mp h).2.2)

theorem edgeThird_mem (hp : p ∈ Frontier.normalized A.K i w) : A.edgeThird i w p ∈ A.K.points := by
  classical
  obtain ⟨y,hy⟩ := hp.1.2.2.2
  apply A.K.face _ y.property
  · intro j
    have pos := hp.1.2.2.1 j
    unfold edgeThird
    split <;> split <;> linarith
  · simp [edgeThird,Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,hp.2]
    norm_num
  · exact fun j hj => (A.edgeThird_support (A.normalized_mem hp) j).mpr ((hy j).mp hj)

theorem normalized_iff :
    p ∈ Frontier.normalized A.K i w ↔ p ∈ A.K.points ∧ p i = 0 ∧ p w = 0 ∧ A.edgeThird i w p ∈ A.K.points := by
  constructor
  · exact fun h => ⟨A.normalized_mem h,h.1.1,h.1.2.1,A.edgeThird_mem h⟩
  rintro ⟨hp,hi,hw,h⟩
  exact ⟨⟨hi,hw,A.K.nonneg _ hp,⟨_,h⟩,A.edgeThird_support hp⟩,A.K.total _ hp⟩

theorem normalized_compact : IsCompact (Frontier.normalized A.K i w) := by
  have eq : Frontier.normalized A.K i w = A.K.points ∩
      ({p | p i = 0} ∩ ({p | p w = 0} ∩ A.edgeThird i w ⁻¹' A.K.points)) :=
    Set.ext fun _ => A.normalized_iff
  rw [eq]
  exact A.K.compact.inter_right ((isClosed_eq (continuous_apply i) continuous_const).inter
    ((isClosed_eq (continuous_apply w) continuous_const).inter
      (A.K.compact.isClosed.preimage (A.edgeThird_cont i w))))

def ray (i : A.V) (q : R3 →ₗ[ℝ] Plane) (p : A.V → ℝ) : Plane :=
  ‖A.dir i q p‖⁻¹ • A.dir i q p

theorem dir_scale (i : A.V) (q : R3 →ₗ[ℝ] Plane) (c : ℝ) (p : A.V → ℝ) :
    A.dir i q (c • p) = c • A.dir i q p := by
  simp only [dir,point,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_smul,
    ← Finset.smul_sum,← smul_sub,map_smul]

theorem dir_cont (i : A.V) (q : R3 →ₗ[ℝ] Plane) : Continuous (A.dir i q) :=
  q.continuous_of_finiteDimensional.comp
    (A.point_continuous.sub ((continuous_finsetSum _ (fun j _ => continuous_apply j)).smul
      continuous_const))

variable {q : R3 →ₗ[ℝ] Plane} (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (inj : Set.InjOn (A.dir i q) (cone A.K i w))
include ne h inj

theorem dir_norm_pos (hp : p ∈ Frontier.normalized A.K i w) : 0 < ‖A.dir i q p‖ := by
  apply norm_pos_iff.mpr
  intro eq
  have z : A.dir i q (0 : A.V → ℝ) = 0 := by simp [dir,point]
  have e := inj hp.1 (cone_zero ne h) (eq.trans z.symm)
  have total := hp.2
  simp [e] at total

theorem ray_norm (hp : p ∈ Frontier.normalized A.K i w) : ‖A.ray i q p‖ = 1 := by
  have pos := A.dir_norm_pos ne h inj hp
  rw [ray,norm_smul_of_nonneg (inv_pos.mpr pos).le,inv_mul_cancel₀ pos.ne']

theorem ray_inj : Set.InjOn (A.ray i q) (Frontier.normalized A.K i w) := by
  intro p hp r hr eq
  have pp := A.dir_norm_pos ne h inj hp
  have pr := A.dir_norm_pos ne h inj hr
  have scaled : ‖A.dir i q p‖⁻¹ • p = ‖A.dir i q r‖⁻¹ • r := by
    apply inj (cone_smul p hp.1 _ (inv_pos.mpr pp)) (cone_smul r hr.1 _ (inv_pos.mpr pr))
    rw [A.dir_scale,A.dir_scale]
    exact eq
  have e : ‖A.dir i q p‖⁻¹ = ‖A.dir i q r‖⁻¹ := by
    have sum := congrArg (fun u : A.V → ℝ => ∑ j, u j) scaled
    simpa only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hp.2,hr.2,mul_one] using sum
  rw [← e] at scaled
  exact smul_right_injective (A.V → ℝ) (inv_pos.mpr pp).ne' scaled

theorem ray_emb :
    IsClosedEmbedding (fun p : ↥(Frontier.normalized A.K i w) => A.ray i q p.val) := by
  letI : CompactSpace ↥(Frontier.normalized A.K i w) := isCompact_iff_compactSpace.mp A.normalized_compact
  have cd : Continuous (fun p : ↥(Frontier.normalized A.K i w) => A.dir i q p.val) :=
    (A.dir_cont i q).comp continuous_subtype_val
  exact ((cd.norm.inv₀ (fun p => (A.dir_norm_pos ne h inj p.property).ne')).smul cd).isClosedEmbedding
    (fun p r e => Subtype.ext (A.ray_inj ne h inj p.property r.property e))

end
end WeakSakuma.FiniteCells
end
end

/-! ## MidWitness -/
section

/-!
# The support of the midpoint and the boundary of a link

Any representative of a face of the link detects whether it lies on
the boundary. An interior midpoint excludes both ends of its edge
from appearing together in the support of a boundary point.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

def bound : Set ↥A.K.points := {x | A.point x.val ∉ interior A.region}

variable {i w : A.V}

theorem bound_iff {p : ↥(cone A.K i w)} {y : ↥A.K.points} (hy : showsFace i w p.val y.val) :
    p ∈ coneBoundary A.bound i w ↔ y ∈ A.bound := by
  constructor
  · rintro ⟨x,hx,showx⟩
    exact A.boundary_faces x y hx (fun j h => (hy j).mpr ((showx j).mp h))
  exact fun h => ⟨y,h,hy⟩

theorem mid_rep (ne : i ≠ w) (h : (cone A.K i w).Nonempty) :
    ∃ u : ↥A.K.points, A.point u.val = A.mid i w ∧ showsFace i w 0 u.val := by
  classical
  obtain ⟨t,mem,f⟩ := (A.restore_near ne (cone_zero ne h) 0).exists
  refine ⟨⟨_,mem⟩,?_,f⟩
  exact (A.restore_formula i w 0 t 0).trans (by simp [point])

theorem mid_interior (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (hi : A.mid i w ∈ interior A.region) :
    ∀ y ∈ A.bound, y.val i = 0 ∨ y.val w = 0 := by
  obtain ⟨u,eq,f⟩ := A.mid_rep ne h
  intro y hy
  by_contra! a
  apply A.boundary_faces y u hy _ (eq.symm ▸ hi)
  intro j hj
  exact (f j).mpr ⟨fun e => a.1 (e ▸ hj),fun e => a.2 (e ▸ hj),rfl⟩

end
end WeakSakuma.FiniteCells
end
end

/-! ## Sector -/
section

/-!
# Connected sets of normal directions at a boundary point

An ambient interior cap in a half-space chart is connected. The zero
normal direction is excluded from its projection by openness. All
directions in the local sector are limits of directions on that cap.
-/
@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Function Filter Metric
noncomputable section

def sector (S : Set Plane) : Set ↥fullPlane.unit := {s | s.val ∈ S}

namespace Sector

def cap (x : HalfSpace3) (r : ℝ) : Set HalfSpace3 :=
  ball x r ∩ {y | 0 < y.val.2}

theorem cap_preconnected (x : HalfSpace3) (r : ℝ) : IsPreconnected (cap x r) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have eq : Subtype.val '' cap x r =
      ball x.val r ∩ {y : Plane × ℝ | 0 < y.2} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz.1,hz.2⟩
    intro h
    exact ⟨⟨y,le_of_lt (show 0 < y.2 from h.2)⟩,⟨h.1,h.2⟩,rfl⟩
  rw [eq]
  exact ((convex_ball _ _).inter
    (convex_halfSpace_gt (LinearMap.snd ℝ Plane ℝ).isLinear 0)).isPreconnected

theorem closure_cap (x : HalfSpace3) (r : ℝ) : ball x r ⊆ closure (cap x r) := by
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min ε (r - dist y x) / 2
  have pos : 0 < min ε (r - dist y x) := lt_min hε (sub_pos.mpr (mem_ball.mp hy))
  have ht : 0 < t := half_pos pos
  have lt : t < min ε (r - dist y x) := half_lt_self pos
  let z : HalfSpace3 := ⟨(y.val.1,y.val.2+t),add_nonneg y.property ht.le⟩
  have d : dist y z = t := by
    rw [Subtype.dist_eq,Prod.dist_eq]
    change max (dist y.val.1 y.val.1) (dist y.val.2 (y.val.2+t)) = t
    rw [dist_self,Real.dist_eq,sub_add_cancel_left,abs_neg,abs_of_pos ht,max_eq_right ht.le]
  have hr : dist z x < r := by
    apply lt_of_le_of_lt (dist_triangle z y x)
    rw [dist_comm z y,d]
    exact (lt_sub_iff_add_lt.mp (lt.trans_le (min_le_right _ _)))
  exact ⟨z,⟨mem_ball.mpr hr,add_pos_of_nonneg_of_pos y.property ht⟩,
    d.trans_lt (lt.trans_le (min_le_left _ _))⟩

variable {E : Set R3} {m : R3}

/-- Near the marked point there is a preconnected set in the ambient
interior, arbitrarily small, whose closure contains a relative neighborhood. -/
theorem chart_cap (hm : m ∈ E)
    (chart : BoundaryChartAt ((Subtype.val : ↥E → R3) ⁻¹' (interior E)ᶜ) ⟨m,hm⟩)
    {G : Set R3} (g : G ∈ 𝓝 m) :
    ∃ C : Set R3, C.Nonempty ∧ IsPreconnected C ∧ C ⊆ interior E ∩ G ∧
      ∀ᶠ z in 𝓝 m, z ∈ E → z ∈ closure C := by
  let a : ↥E := ⟨m,hm⟩
  obtain ⟨e,src,base⟩ := chart
  let v := (Subtype.val : ↥E → R3) ∘ e.symm
  have cv (z) (h : z ∈ e.target) : ContinuousAt v z :=
    continuousAt_subtype_val.comp (e.continuousAt_symm h)
  have same : v (e a) = m := congrArg Subtype.val (e.left_inv src)
  have tgt := e.map_source src
  have g' : v ⁻¹' G ∈ 𝓝 (e a) := cv _ tgt (show G ∈ 𝓝 (v (e a)) from same.symm ▸ g)
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds tgt) g')
  let D := cap (e a) r
  have dne : D.Nonempty := Set.Nonempty.of_closure ⟨e a,closure_cap _ _ (mem_ball_self pos)⟩
  refine ⟨v '' D,dne.image v,(cap_preconnected _ _).image v
    (fun z hz => (cv _ (sub hz.1).1).continuousWithinAt),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨ht,hg⟩ := sub hz.1
    refine ⟨?_,hg⟩
    by_contra no
    have eq := (base _ (e.map_target ht)).mp no
    rw [e.right_inv ht] at eq
    exact (show 0 < z.val.2 from hz.2).ne' eq
  have near : e.source ∩ e ⁻¹' ball (e a) r ∈ 𝓝 a :=
    inter_mem (e.open_source.mem_nhds src) (e.continuousAt src (ball_mem_nhds _ pos))
  obtain ⟨δ,hδ,mem⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [ball_mem_nhds m hδ] with z hz h
  let b := (⟨z,h⟩ : ↥E)
  have bh : b ∈ ball a δ := hz
  obtain ⟨s,t⟩ := mem bh
  have zc : v (e b) ∈ closure (v '' D) :=
    mem_closure_image (cv _ (e.map_source s)) (closure_cap _ _ t)
  have eq : v (e b) = z := congrArg Subtype.val (e.left_inv s)
  rwa [eq] at zc

variable {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

theorem interior_normal (op : IsOpenMap q)
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) :
    ∀ᶠ x in 𝓝 m, x ∈ interior E → q (x-m) ∈ interior S := by
  filter_upwards [near.eventually_nhds] with x hx h
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset ((op.comp (isOpenMap_sub_right m)).image_mem_nhds
    (inter_mem (mem_interior_iff_mem_nhds.mp h) hx))
  rintro _ ⟨z,⟨h₁,h₂⟩,rfl⟩
  exact h₂.mp h₁

theorem zero_not_interior (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S)
    (bd : m ∉ interior E) : (0 : Plane) ∉ interior S := by
  intro inS
  have c : Continuous (fun z => q (z-m)) :=
    q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have g : (fun z => q (z-m)) ⁻¹' S ∈ 𝓝 m :=
    c.continuousAt (show S ∈ 𝓝 (q (m-m)) by simpa using mem_interior_iff_mem_nhds.mp inS)
  apply bd
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [near,g] with z hz h using hz.mpr h

def unitDir (p : Plane) := ‖p‖⁻¹ • p

theorem cont_unitDir {p : Plane} (h : p ≠ 0) : ContinuousAt unitDir p :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id

theorem unitDir_norm {p : Plane} (h : p ≠ 0) : ‖unitDir p‖ = 1 := by
  rw [unitDir,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem unitDir_mem
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    {p : Plane} (h : p ≠ 0) (hp : p ∈ interior S) :
    ∃ v ∈ interior (sector S), v.val = unitDir p := by
  let v : ↥fullPlane.unit := ⟨unitDir p,mem_univ _,unitDir_norm h⟩
  have pos := norm_pos_iff.mpr h
  let f := fun w : ↥fullPlane.unit => ‖p‖ • w.val
  have cf : Continuous f := (continuous_const_smul ‖p‖).comp continuous_subtype_val
  have eq : f v = p := smul_inv_smul₀ pos.ne' p
  have sub : f ⁻¹' interior S ⊆ sector S := fun w hw =>
    (hom _ _ pos).mp (interior_subset hw)
  exact ⟨v,interior_maximal sub (isOpen_interior.preimage cf)
    (show f v ∈ interior S by rwa [eq]),rfl⟩

theorem dir_limit (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S)
    {C : Set R3} (cl : ∀ᶠ z in 𝓝 m, z ∈ E → z ∈ closure C) :
    Subtype.val '' sector S ⊆ closure ((fun x => unitDir (q (x-m))) '' C) := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨w,hw⟩ := onto v.val
  have lim : Tendsto (fun t : ℝ => m+t • w) (𝓝[>] 0) (𝓝 m) := by
    have c : Continuous (fun t : ℝ => m+t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ct : Tendsto (fun t : ℝ => m+t • w) (𝓝[>] 0) (𝓝 (m+(0:ℝ) • w)) :=
      c.continuousWithinAt
    rwa [zero_smul,add_zero] at ct
  obtain ⟨t,ht,a,b⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t > 0 from self_mem_nhdsWithin).and
    (lim.eventually (near.and cl)) |>.exists
  have eq : q (m+t • w-m) = t • v.val := by rw [add_sub_cancel_left,map_smul,hw]
  have mem : m + t • w ∈ closure C := b (a.mpr (eq.symm ▸ (hom _ _ ht).mpr hv))
  have n : ‖v.val‖ = 1 := v.property.2
  have sz : ‖q (m+t • w-m)‖ = t := by rw [eq,norm_smul_of_nonneg ht.le,n,mul_one]
  have nonzero := norm_pos_iff.mp (sz.symm ▸ ht : 0 < ‖q (m+t • w-m)‖)
  have ct : ContinuousAt (fun x => unitDir (q (x-m))) (m+t • w) :=
    (cont_unitDir nonzero).comp (f := fun x => q (x-m))
      (q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).continuousAt
  have c := mem_closure_image ct mem
  have res : unitDir (q (m+t • w-m)) = v.val := by
    rw [unitDir,sz,eq,inv_smul_smul₀ ht.ne']
  exact res ▸ c

end Sector

open Sector

/-- A cone model at a half-space boundary point has connected angular
section and contains a nonempty relatively open arc. -/
theorem sector_connected {E : Set R3} {m : R3} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}
    (op : IsOpenMap q) (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S)
    (hm : m ∈ E) (bd : m ∉ interior E)
    (chart : BoundaryChartAt ((Subtype.val : ↥E → R3) ⁻¹' (interior E)ᶜ) ⟨m,hm⟩) :
    IsPreconnected (sector S) ∧ (interior (sector S)).Nonempty := by
  obtain ⟨C,ne,pc,sub,cl⟩ := chart_cap hm chart
    (G := {x | x ∈ interior E → q (x-m) ∈ interior S}) (interior_normal op near)
  have inS (x) (h : x ∈ C) : q (x-m) ∈ interior S := (sub h).2 (sub h).1
  have nz (x) (h : x ∈ C) : q (x-m) ≠ 0 :=
    fun e => zero_not_interior near bd (e ▸ inS x h)
  let u := fun x => unitDir (q (x-m))
  have c : ContinuousOn u C := fun x hx =>
    ((cont_unitDir (nz x hx)).comp (f := fun x => q (x-m))
      (q.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)).continuousAt).continuousWithinAt
  constructor
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    refine (pc.image u c).subset_closure ?_ (dir_limit onto hom near cl)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,e⟩ := unitDir_mem hom (nz x hx) (inS x hx)
    exact ⟨v,interior_subset hv,e⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨v,hv,_⟩ := unitDir_mem hom (nz x hx) (inS x hx)
  exact ⟨v,hv⟩

end
end WeakSakuma.Frontier
end
end

/-! ## SectorInterior -/
section

/-!
# Relative interior of the normal section

The angular interior detects the ambient interior away from the axis.
On the axis the criterion is that the entire circle occurs.
-/
@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Function Filter Metric
noncomputable section
variable {E : Set R3} {m : R3} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

namespace Sector

theorem mem_unitDir (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    {p : Plane} (h : p ≠ 0) : unitDir p ∈ S ↔ p ∈ S :=
  hom p _ (inv_pos.mpr (norm_pos_iff.mpr h))

theorem interior_of_direction
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    {p : Plane} (h : p ≠ 0) {s : ↥fullPlane.unit} (hs : s ∈ interior (sector S))
    (e : unitDir p = s.val) : p ∈ interior S := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  apply mem_interior_iff_mem_nhds.mpr
  have away : ∀ᶠ z in 𝓝 p, z ≠ 0 := isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h
  filter_upwards [away,cont_unitDir h (ball_mem_nhds (unitDir p) hδ)] with z nz hz
  apply (mem_unitDir hom nz).mp
  let t : ↥fullPlane.unit := ⟨unitDir z,mem_univ _,unitDir_norm nz⟩
  apply sub (a := t)
  rw [mem_ball,Subtype.dist_eq]
  change dist (unitDir z) s.val < δ
  rw [← e]
  exact hz

theorem interior_scale_iff
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (s : ↥fullPlane.unit) {t : ℝ} (ht : 0 < t) :
    t • s.val ∈ interior S ↔ s ∈ interior (sector S) := by
  have sz : ‖t • s.val‖ = t := by
    have norm : ‖s.val‖ = 1 := s.property.2
    rw [norm_smul_of_nonneg ht.le,norm,mul_one]
  have nz : t • s.val ≠ 0 := norm_pos_iff.mp (sz.symm ▸ ht)
  have eq : unitDir (t • s.val) = s.val := by
    rw [unitDir,sz,inv_smul_smul₀ ht.ne']
  constructor
  · intro h
    obtain ⟨w,hw,ew⟩ := unitDir_mem hom nz h
    exact (show w = s from Subtype.ext (ew.trans eq)) ▸ hw
  exact fun h => interior_of_direction hom nz h eq

theorem interior_test (op : IsOpenMap q)
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) :
    ∀ᶠ z in 𝓝 m, z ∈ interior E ↔ q (z-m) ∈ interior S := by
  have c : Continuous (fun z => q (z-m)) :=
    q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  filter_upwards [interior_normal op near,near.eventually_nhds] with z h loc
  refine ⟨h,fun hz => mem_interior_iff_mem_nhds.mpr ?_⟩
  have hp : (fun x => q (x-m)) ⁻¹' S ∈ 𝓝 z :=
    c.continuousAt (mem_interior_iff_mem_nhds.mp hz)
  filter_upwards [loc,hp] with x hx hxs using hx.mpr hxs

end Sector
open Sector

theorem sector_test (op : IsOpenMap q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) :
    ∀ᶠ z in 𝓝 m, ∀ s : ↥fullPlane.unit, ∀ t : ℝ, 0 < t → q (z-m) = t • s.val →
      (z ∈ interior E ↔ s ∈ interior (sector S)) := by
  filter_upwards [interior_test op near] with z hz s t ht e
  rw [hz,e,interior_scale_iff hom s ht]

theorem sector_all (op : IsOpenMap q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) (hm : m ∈ E) :
    sector S = univ ↔ m ∈ interior E := by
  have test := (interior_test op near).self_of_nhds
  rw [sub_self,map_zero] at test
  rw [test]
  constructor
  · intro all
    have z := near.self_of_nhds.mp hm
    rw [sub_self,map_zero] at z
    have whole : S = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases h : p = 0
      · exact h.symm ▸ z
      apply (mem_unitDir hom h).mp
      exact show (⟨unitDir p,mem_univ _,unitDir_norm h⟩ : ↥fullPlane.unit) ∈ sector S by
        rw [all]
        exact mem_univ _
    rw [whole,interior_univ]
    exact mem_univ _
  intro z
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp z)
  apply eq_univ_of_forall
  intro v
  apply (hom v.val _ (half_pos hδ)).mp
  apply sub
  have n : ‖v.val‖ = 1 := v.property.2
  rw [mem_ball,dist_zero_right,norm_smul_of_nonneg (half_pos hδ).le,n,mul_one]
  exact half_lt_self hδ

end
end WeakSakuma.Frontier
end
end

/-! ## ViewMap -/
section

/-!
# How a triangular link meets the boundary

At a point of the normalized link, move a little way from the midpoint
towards the point. The resulting barycentric coordinates detect the
full support of the corresponding simplex. The same test point lies on
a positive multiple of the projected ray in the normal plane.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Filter Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)
variable {i w : A.V} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

theorem ray_test (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (inj : InjOn (A.dir i q) (cone A.K i w)) (op : IsOpenMap q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S)
    (p : ↥(Frontier.normalized A.K i w)) (r : ↥fullPlane.unit)
    (hr : r.val = A.ray i q p.val) :
    r ∈ sector S ∧ ((⟨p.val,p.property.1⟩ : ↥(cone A.K i w)) ∈ coneBoundary A.bound i w ↔
        r ∉ interior (sector S)) := by
  classical
  let v := A.point p.val - (∑ j, p.val j) • A.center i
  let z := fun t : ℝ => A.mid i w + t • v
  have ct : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have lim : Tendsto z (𝓝[>] 0) (𝓝 (A.mid i w)) := by
    simpa [z] using ct.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ)) |>.tendsto
  have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨⟨ht,hy,face⟩,hz⟩,bd⟩ :=
    (((ht'.and (A.restore_near ne p.property.1 0)).and (lim.eventually near)).and
       (lim.eventually (sector_test op hom near))).exists
  let y : ↥A.K.points := ⟨_,hy⟩
  have eq : A.point y.val = z t := (A.restore_formula i w 0 t p.val).trans (by simp [z,v])
  have pos := A.dir_norm_pos ne h inj p.property
  have plus := mul_pos ht pos
  have e : q (z t - A.mid i w) = (t * ‖A.dir i q p.val‖) • r.val := by
    rw [hr,ray,mul_smul,smul_inv_smul₀ pos.ne']
    simp [z, v, dir]
  have inR : z t ∈ A.region := eq ▸ A.point_in_region y.property
  refine ⟨(hom _ _ plus).mp (e ▸ hz.mp inR),?_⟩
  rw [A.bound_iff (p := ⟨p.val,p.property.1⟩) (y := y) face]
  change A.point y.val ∉ interior A.region ↔ _
  rw [eq,bd r _ plus e]

end
end WeakSakuma.FiniteCells
end
end

/-! ## RayOnto -/
section

/-!
# Every allowed transverse direction occurs on the normalized edge link

Lift a short transverse ray to the arrangement. Compactness of the faces
opposite the edge vertices ensures both edge coordinates stay positive.
Deleting those two coordinates and normalizing then gives a point of the link.
-/

@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Filter Function Frontier
noncomputable section

variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

/-- A nonzero coordinate at a point stays positive on all nearby realizations. -/
theorem coord_persists {x : R3} {u : ↥A.K.points} {i : A.V}
    (rep : A.point u.val = x) (nz : u.val i ≠ 0) :
    ∀ᶠ z in 𝓝 x, ∀ y : ↥A.K.points, A.point y.val = z → 0 < y.val i := by
  let B := A.K.points ∩ {v : A.V → ℝ | v i = 0}
  have c : IsCompact B := A.K.compact.inter_right
    (isClosed_eq (continuous_apply i) continuous_const)
  have avoid : x ∈ (A.point '' B)ᶜ := by
    rintro ⟨v,⟨hv,e⟩,p⟩
    have same := A.inj u.property hv (rep.trans p.symm)
    exact nz (by rw [same]; exact e)
  apply Eventually.mono ((c.image A.point_continuous).isClosed.isOpen_compl.mem_nhds avoid)
  intro z hz y hy
  exact lt_of_le_of_ne (A.K.nonneg _ y.property i)
    (fun e => hz ⟨y.val,⟨y.property,e.symm⟩,hy⟩)

variable {i w : A.V} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

/-- Omitting both endpoint masses projects away exactly the edge direction. -/
theorem dir_forget [DecidableEq A.V] (ne : i ≠ w)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w)
    (y : ↥A.K.points) :
    A.dir i q (forget i w y.val) = q (A.point y.val - A.mid i w) := by
  have e : forget w i y.val = forget i w y.val := by
    ext v
    simp only [forget,or_comm]
  have rep := A.restore_point i w (y.val w) (forget w i y.val)
  rw [restore_forget w i _ ne.symm y.val rfl (A.K.total _ y.property),e] at rep
  have va : q (A.vec i w) = 0 := (ker _).mpr ⟨1,(one_smul ℝ _).symm⟩
  have mm : A.mid i w = A.center i + (1/2:ℝ) • A.vec i w := by
    unfold mid vec
    module
  rw [rep,mm,map_sub,map_add,map_add,map_add,map_smul,map_smul,va,smul_zero,
    smul_zero,add_zero,add_sub_cancel_left,dir]

/-- Normalize a nonzero transverse displacement without changing its unit direction. -/
theorem ray_of_displacement (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    {p : A.V → ℝ} (hp : p ∈ cone A.K i w) {s : Plane} (sn : ‖s‖ = 1)
    {t : ℝ} (ht : 0 < t) (eq : A.dir i q p = t • s) :
    ∃ r : ↥(Frontier.normalized A.K i w), A.ray i q r.val = s := by
  have nz : p ≠ 0 := by
    intro bad
    have n := congrArg norm eq
    rw [bad, norm_smul_of_nonneg ht.le,sn,mul_one] at n
    exact ht.ne (by simpa [dir,point] using n)
  have pos : 0 < ∑ j, p j := (coneRadius ne h).pos ⟨p,hp⟩ nz
  let c := (∑ j, p j)⁻¹
  have hc : 0 < c := inv_pos.mpr pos
  have sum : ∑ j, (c • p) j = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  refine ⟨⟨c • p,cone_smul _ hp c hc,sum⟩,?_⟩
  change A.ray i q (c • p) = s
  rw [ray,A.dir_scale,eq,smul_smul c t s,norm_smul_of_nonneg (mul_pos hc ht).le,
    sn,mul_one,inv_smul_smul₀ (mul_pos hc ht).ne']

/-- Surjectivity onto all unit directions in the local transverse cone. -/
theorem ray_onto (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w)
    (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S)
    (midrep : ∃ u : ↥A.K.points, A.point u.val = A.mid i w ∧ showsFace i w 0 u.val)
    {s : Plane} (sn : ‖s‖ = 1) (hs : s ∈ S) :
    ∃ p : ↥(Frontier.normalized A.K i w), A.ray i q p.val = s := by
  classical
  obtain ⟨u,rep,f⟩ := midrep
  have fi : u.val i ≠ 0 := fun a => ((f i).mp a).1 rfl
  have fw : u.val w ≠ 0 := fun a => ((f w).mp a).2.1 rfl
  obtain ⟨v,hv⟩ := onto s
  let g := fun t : ℝ => A.mid i w + t • v
  have tend : Tendsto g (𝓝[>] 0) (𝓝 (A.mid i w)) := by
    have cg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [ContinuousWithinAt,g,zero_smul,add_zero] using
      (cg.continuousWithinAt (x := (0:ℝ)) (s := Ioi (0:ℝ)))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,reg,ci,cw⟩ := (pos.and (tend.eventually (near.and
    ((A.coord_persists rep fi).and (A.coord_persists rep fw))))).exists
  have eq : q (g t - A.mid i w) = t • s := by
    unfold g
    rw [add_sub_cancel_left,map_smul,hv]
  have mem : g t ∈ A.region := reg.mpr (eq.symm ▸ (hom _ _ ht).mpr hs)
  obtain ⟨y,hy,py,_⟩ := A.surj _ mem
  let Y : ↥A.K.points := ⟨y,hy⟩
  refine A.ray_of_displacement ne h (forget_mem i w Y (ci Y py) (cw Y py)) sn ht ?_
  rw [A.dir_forget ne ker Y,show A.point Y.val = g t from py,eq]

end
end WeakSakuma.FiniteCells
end
end

/-! ## ArrPresentation -/
section

/-!
# Realizing the compact exterior by its sign-face complex

The affine barycentric map is an embedding by compactness. Its image
is the given region. The exterior boundary charts therefore use the
same boundary as the one determined by the region's ambient interior.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Function Topology Radial Metric
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

variable {F : Domain → R3} {R : ℝ}

def presentation (eq : A.region = exterior F R) : Presentation F R where
  V := A.V
  K := A.K
  dim := A.dim
  e := A.realize
  emb := A.realize_embedding
  image := A.realize_range.trans eq

theorem chart_region (eq : A.region = exterior F R) (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R)
    {m : R3} (hm : m ∈ A.region) (bd : m ∉ interior A.region) :
    BoundaryChartAt ((Subtype.val : ↥A.region → R3) ⁻¹' (interior A.region)ᶜ) ⟨m,hm⟩ := by
  let e := A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr A.realize_range)
  have same (p : ↥A.region) : p.val ∉ interior A.region ↔
      e.symm p ∈ (A.presentation eq).openPartᶜ := by
    change p.val ∉ interior A.region ↔ (e (e.symm p)).val ∉ inside F R
    rw [e.apply_symm_apply,← interior_exterior cf,← eq]
  exact BoundaryChartAt.pullback (e := e.symm.toOpenPartialHomeomorph)
    (D := (A.presentation eq).openPartᶜ) (mem_univ _) (fun p _ => same p)
    ((A.presentation eq).boundary_charts cf hi ho bound _ ((same ⟨m,hm⟩).mp bd))

end
end WeakSakuma.FiniteCells
end
end

/-! ## MidCone -/
section

/-!
# A conical neighborhood transverse to an arrangement edge

At the midpoint the active affine tests vanish on the whole edge.
The remaining tests have fixed strict signs nearby. Consequently membership
near the midpoint is determined by a cone in the quotient by the edge line.
-/

@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Filter Function
noncomputable section

/-- Project along a given nonzero direction by identifying the quotient with the plane. -/
theorem project_along {v : R3} (ne : v ≠ 0) :
    ∃ q : R3 →ₗ[ℝ] Plane, (∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • v) ∧ Surjective q := by
  let W := Submodule.span ℝ ({v} : Set R3)
  have d : Module.finrank ℝ (R3 ⧸ W) = Module.finrank ℝ Plane := by
    have d₁ : Module.finrank ℝ W = 1 := finrank_span_singleton ne
    have d₂ : Module.finrank ℝ R3 = 3 := by norm_num [R3]
    have d₃ : Module.finrank ℝ Plane = 2 := by norm_num [Plane]
    have d := W.finrank_quotient_add_finrank
    omega
  let e : (R3 ⧸ W) ≃ₗ[ℝ] Plane := LinearEquiv.ofFinrankEq _ _ d
  refine ⟨e.toLinearMap.comp W.mkQ,?_,e.surjective.comp W.mkQ_surjective⟩
  intro x
  change e (W.mkQ x) = 0 ↔ _
  rw [e.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  simp only [W,Submodule.mem_span_singleton,eq_comm]

variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

/-- For comparable faces no test can have opposite strict signs at the two centers. -/
theorem active_mid {i w : A.V} (h : (Frontier.cone A.K i w).Nonempty)
    (k : J) (hk : (A.test k).eval (A.mid i w) = 0) : (A.test k).L (A.vec i w) = 0 := by
  obtain ⟨p,_,_,_,y,f⟩ := h
  have comp := y.property.2.2 i w
    (fun a => ((f i).mp a).1 rfl) (fun a => ((f w).mp a).2.1 rfl)
  rw [← A.center_label i,← A.center_label w] at comp
  have mix : (A.test k).eval (A.center i) + (A.test k).eval (A.center w) = 0 := by
    rw [mid,smul_add,AffineTest.eval_mix _ _ _ (by norm_num)] at hk
    linarith
  have eq : (A.test k).eval (A.center w) = (A.test k).eval (A.center i) := by
    rcases comp with le|ge
    · obtain ⟨pos,neg⟩ := A.sub_iff.mp le
      rcases le_total 0 ((A.test k).eval (A.center i)) with b|b
      · linarith [pos k b]
      linarith [neg k b]
    obtain ⟨pos,neg⟩ := A.sub_iff.mp ge
    rcases le_total 0 ((A.test k).eval (A.center w)) with b|b
    · linarith [pos k b]
    linarith [neg k b]
  rw [vec,map_sub,sub_eq_zero]
  unfold AffineTest.eval at eq
  linarith only [eq]

/-- For points near m a positive rescaling modulo the edge line preserves
all signs. Only the active tests require the actual factor. -/
theorem label_rescale {m x y : R3} (hx : A.label x ⊆ A.label m)
    (hy : A.label y ⊆ A.label m) {t : ℝ} (ht : 0 < t)
    (active : ∀ k, (A.test k).eval m = 0 → (A.test k).eval y = t * (A.test k).eval x) :
    A.label x ⊆ A.label y := by
  obtain ⟨xp,xn⟩ := A.sub_iff.mp hx
  obtain ⟨yp,yn⟩ := A.sub_iff.mp hy
  apply A.sub_iff.mpr
  constructor
  · intro k pos
    by_contra! neg
    exact neg.not_ge ((active k ((yn k neg.le).antisymm (xp k pos))).symm ▸
      mul_nonneg ht.le pos)
  intro k neg
  by_contra! pos
  exact pos.not_ge ((active k ((xn k neg).antisymm (yp k pos.le))).symm ▸
    mul_nonpos_of_nonneg_of_nonpos ht.le neg)

/-- The region is locally the inverse image of a plane cone under
projection along the edge direction. -/
theorem local_cone {i w : A.V} (ne : i ≠ w) (h : (Frontier.cone A.K i w).Nonempty) :
    ∃ q : R3 →ₗ[ℝ] Plane, (∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w) ∧
      Surjective q ∧ ∃ S : Set Plane,
      (∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S)) ∧
      ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S := by
  have nz : A.vec i w ≠ 0 := by
    intro e
    apply ne
    apply Subtype.ext
    rw [← A.center_label i,← A.center_label w,sub_eq_zero.mp e]
  obtain ⟨q,ker,sur⟩ := project_along nz
  let m := A.mid i w
  let S := {v : Plane | ∃ x ∈ A.region, A.label x ⊆ A.label m ∧
    ∃ t : ℝ, 0 < t ∧ v = t • q (x - m)}
  have scale (v : Plane) (r : ℝ) (hr : 0 < r) (hv : v ∈ S) : r • v ∈ S := by
    obtain ⟨x,hx,sub,t,ht,rfl⟩ := hv
    exact ⟨x,hx,sub,r*t,mul_pos hr ht,(mul_smul _ _ _).symm⟩
  refine ⟨q,ker,sur,S,fun v r hr => ⟨?_,scale v r hr⟩,?_⟩
  · intro hv
    simpa only [inv_smul_smul₀ hr.ne'] using scale _ _ (inv_pos.mpr hr) hv
  apply (A.labels_near m).mono
  intro z hz
  constructor
  · intro reg
    exact ⟨z,reg,hz,1,one_pos,(one_smul ℝ _).symm⟩
  rintro ⟨x,hx,sub,t,ht,eq⟩
  have diff : q ((z-m) - t • (x-m)) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]
    exact eq
  obtain ⟨s,es⟩ := (ker _).mp diff
  have incl : A.label x ⊆ A.label z := by
    apply A.label_rescale sub hz ht
    intro k hk
    have line := A.active_mid h k hk
    have ev := congrArg (A.test k).L es
    rw [map_sub,map_sub,map_smul,map_sub,map_smul,line,smul_zero,smul_eq_mul,
      sub_eq_zero,sub_eq_zero.mp hk] at ev
    exact ev
  exact A.saturated _ hx _ (A.sub_iff.mp incl).1 (A.sub_iff.mp incl).2

end
end WeakSakuma.FiniteCells
end
end

/-! ## ArcClass -/
section

/-!
# Classification of proper connected sets of directions

A point missing from the directions provides a global angular coordinate
on the set. Compactness and connectedness make the lifted set a closed
interval. The coordinate is open, so its two endpoints are precisely the
directions outside the relative interior on the square.
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Function Topology unitInterval
noncomputable section

private def arcHomeo : I ≃ₜ ↥upperPlane.unit := by
  have h : Injective arc := by
    intro x y h
    simpa only [loopEq, Bool.false_eq_true, false_and, or_false] using (arc_eq x y).mp h
  have c : Continuous arc := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous fun t : I =>
      (max (-1 : ℝ) (min 1 (4*t.val-2)),min 1 (2-|4*t.val-2|))
    fun_prop
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective arc ⟨h,arc_surj⟩) c

private theorem square_cut {S : Set ↥fullPlane.unit} (proper : S ≠ univ) :
    ∃ h : OpenPartialHomeomorph ↥fullPlane.unit ℝ, S ⊆ h.source := by
  obtain ⟨x,hx⟩ := (ne_univ_iff_exists_notMem S).mp proper
  have eq : fullPlane.unit = Metric.sphere (0 : ℝ × ℝ) 1 := by
    ext p
    change p ∈ (univ : Set (ℝ × ℝ)) ∧ ‖p‖ = 1 ↔ _
    simp
  let s := (Homeomorph.setCongr eq).trans square.symm
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective (s x)
  refine ⟨s.transOpenPartialHomeomorph (AddCircle.openPartialHomeomorphCoe (1:ℝ) t).symm, ?_⟩
  rw [Homeomorph.transOpenPartialHomeomorph_source]
  intro y hy
  change s y ≠ (t : AddCircle (1:ℝ))
  exact fun k => hx ((s.injective (k.trans ht)) ▸ hy)

private theorem coord_interior {X : Type} [TopologicalSpace X] (h : OpenPartialHomeomorph X ℝ)
    {S : Set X} (sub : S ⊆ h.source) {x : X} (hx : x ∈ S) :
    x ∈ interior S ↔ h x ∈ interior (h '' S) := by
  constructor
  · intro xi
    have o := h.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans sub)
    exact interior_maximal (image_mono interior_subset) o (mem_image_of_mem _ xi)
  intro xi
  have inc : h '' S ⊆ h.symm.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact h.map_source (sub hz)
  have o := h.symm.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans inc)
  have back : h.symm '' interior (h '' S) ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv,rfl⟩ := interior_subset hu
    rwa [h.left_inv (sub hv)]
  exact interior_maximal back o ⟨_,xi,h.left_inv (sub hx)⟩

theorem arc_class {S : Set ↥fullPlane.unit} (closed : IsCompact S) (conn : IsPreconnected S)
    (proper : S ≠ univ) (op : (interior S).Nonempty) :
    ∃ e : ↥S ≃ₜ ↥upperPlane.unit, ∀ s : ↥S, s.val ∉ interior S ↔ (e s).val.2 = 0 := by
  obtain ⟨h,sub⟩ := square_cut proper
  have c := h.continuousOn.mono sub
  have compact := closed.image_of_continuousOn c
  have ne := (op.mono interior_subset).image h
  obtain ⟨a,lo⟩ := compact.exists_isLeast ne
  obtain ⟨b,hi⟩ := compact.exists_isGreatest ne
  have interval : h '' S = Icc a b :=
    Subset.antisymm (fun _ hy => ⟨lo.2 hy,hi.2 hy⟩)
      ((conn.image _ c).ordConnected.out lo.1 hi.1)
  have inner (s : ↥S) : s.val ∈ interior S ↔ h s.val ∈ Ioo a b := by
    rw [coord_interior h sub s.property, interval, interior_Icc]
  obtain ⟨u,hu⟩ := op
  have v := (inner ⟨u,interior_subset hu⟩).mp hu
  have lt := v.1.trans v.2
  let f : ↥S → ↥(Icc a b) := fun s => ⟨h s.val,by rw [← interval]; exact mem_image_of_mem _ s.property⟩
  have bij : Bijective f := by
    constructor
    · exact fun x y e => Subtype.ext (h.injOn (sub x.property) (sub y.property) (congrArg Subtype.val e))
    intro y
    obtain ⟨x,hx,eq⟩ := (show y.val ∈ h '' S by rw [interval]; exact y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp closed
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij)
    (show Continuous f from c.restrict.subtype_mk _)
  refine ⟨(e.trans (iccHomeoI a b lt)).trans arcHomeo, fun s => ?_⟩
  change s.val ∉ interior S ↔ (arc (iccHomeoI a b lt (f s))).val.2 = 0
  rw [arc_end,inner s]
  have coe : ∀ t : I, t = 0 ↔ t.val = 0 := fun _ => Subtype.ext_iff
  have coe' : ∀ t : I, t = 1 ↔ t.val = 1 := fun _ => Subtype.ext_iff
  rw [coe,coe',iccHomeoI_apply_coe,div_eq_zero_iff,div_eq_one_iff_eq (sub_pos.mpr lt).ne']
  have mem := (f s).property
  change h s.val ∈ Icc a b at mem
  change h s.val ∉ Ioo a b ↔ (h s.val - a = 0 ∨ b - a = 0) ∨ h s.val - a = b - a
  simp only [mem_Icc,mem_Ioo] at *
  grind

end
end WeakSakuma.Frontier
end
end

/-! ## ArrLinks -/
section

/-!
# Edge links of an exterior cut out by finitely many planes

The quotient along an edge sends its normalized link homeomorphically
onto a sector of the unit circle. At an interior midpoint the sector
is the circle. At a boundary midpoint its two ends are precisely the
directions belonging to the boundary subcomplex.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Function Filter Frontier Radial
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)
variable {i w : A.V} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

theorem view (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w) (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S) :
    IsCompact (sector S) ∧
    ∃ e : ↥(Frontier.normalized A.K i w) ≃ₜ ↥(sector S), ∀ p,
      (⟨p.val,p.property.1⟩ : ↥(cone A.K i w)) ∈ coneBoundary A.bound i w ↔
        (e p).val ∉ interior (sector S) := by
  have inj := A.dir_inj ne ker
  let N := Frontier.normalized A.K i w
  letI : CompactSpace ↥N := isCompact_iff_compactSpace.mp A.normalized_compact
  let r : ↥N → ↥fullPlane.unit := fun p =>
    ⟨A.ray i q p.val,mem_univ _,A.ray_norm ne h inj p.property⟩
  have test (p : ↥N) := A.ray_test ne h inj (q.isOpenMap_of_finiteDimensional onto)
    hom near p (r p) rfl
  have cr : Continuous r := (A.ray_emb ne h inj).continuous.subtype_mk _
  have ir : Injective r := fun _ _ e => (A.ray_emb ne h inj).injective (congrArg Subtype.val e)
  have eq : range r = sector S := by
    refine Subset.antisymm (range_subset_iff.mpr (fun p => (test p).1)) ?_
    intro b hb
    obtain ⟨p,hp⟩ := A.ray_onto ne h ker onto hom near (A.mid_rep ne h) (s := b.val)
      b.property.2 hb
    exact ⟨p,Subtype.ext hp⟩
  have compact := isCompact_range cr
  rw [eq] at compact
  let e := (cr.isClosedEmbedding ir).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr eq)
  exact ⟨compact,e,fun p => (test p).2⟩

theorem edge_links (localCharts : ∀ {m : R3} (hm : m ∈ A.region), m ∉ interior A.region →
    BoundaryChartAt ((Subtype.val : ↥A.region → R3) ⁻¹' (interior A.region)ᶜ) ⟨m,hm⟩) :
    EdgeLinks A.K A.bound := by
  refine ⟨A.boundary_faces,?_⟩
  intro i w ne h
  obtain ⟨q,ker,onto,S,hom,near⟩ := A.local_cone ne h
  obtain ⟨compact,e,mark⟩ := A.view ne h ker onto hom near
  have op := q.isOpenMap_of_finiteDimensional onto
  obtain ⟨z,hz,_⟩ := A.mid_rep ne h
  have hm : A.mid i w ∈ A.region := hz ▸ A.point_in_region z.property
  have all := sector_all op hom near hm
  by_cases inside : A.mid i w ∈ interior A.region
  · exact .inl ⟨A.mid_interior ne h inside,
      ⟨e.trans ((Homeomorph.setCongr (all.mpr inside)).trans (Homeomorph.Set.univ _))⟩⟩
  obtain ⟨conn,nonempty⟩ := sector_connected op onto hom near hm inside (localCharts hm inside)
  obtain ⟨a,ends⟩ := arc_class compact conn (mt all.mp inside) nonempty
  exact .inr ⟨e.trans a,fun p => (mark p).trans (ends (e p))⟩

theorem exterior_links {F : Radial.Domain → R3} {R : ℝ} (eq : A.region = exterior F R)
    (cf : Continuous F) (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (big : F '' Tube ⊆ Metric.ball (0:R3) R) :
    EdgeLinks (A.presentation eq).K (A.presentation eq).openPartᶜ := by
  have bd : (A.presentation eq).openPartᶜ = A.bound := by
    ext x
    change A.point x.val ∉ inside F R ↔ A.point x.val ∉ interior A.region
    rw [eq,interior_exterior cf]
  rw [bd]
  exact A.edge_links (A.chart_region eq cf hi ho big)

end
end WeakSakuma.FiniteCells
end
end

/-! ## PlaneCover -/
section

/-!
# The PL tube boundary lies in a finite collection of affine planes

Use two real angle parameters for the wall. Each affine formula in
these parameters has image contained in a plane, even when degenerate.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Radial Tame.Poly
noncomputable section

theorem PlaneTest.contains (c a b : R3) :
    ∃ p : PlaneTest, ∀ u v : ℝ, p.eval (c + u • a + v • b) = 0 := by
  let d : Bool → R3 := fun i => if i then a else b
  let V := Submodule.span ℝ (range d)
  have proper : V < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have h := finrank_le_of_span_eq_top (R := ℝ) (v := d) eq
    rw [Fintype.card_bool] at h
    have dim := r3_dim
    omega
  obtain ⟨L,ne,ker⟩ := V.exists_le_ker_of_lt_top proper
  have la : L a = 0 := ker (Submodule.subset_span (show a ∈ range d from ⟨true,rfl⟩))
  have lb : L b = 0 := ker (Submodule.subset_span (show b ∈ range d from ⟨false,rfl⟩))
  refine ⟨⟨⟨L,L c⟩,ne⟩,fun u v => ?_⟩
  simp [AffineTest.eval,la,lb]

theorem rim_planes {F : Domain → R3} (pl : Tame.Subdivision.WrapPL F) :
    ∃ S : Set PlaneTest, S.Finite ∧ ∀ s : T, ∀ y : Plane, ‖y‖ = 1 →
      ∃ p ∈ S, p.eval (F (s,y)) = 0 := by
  let D := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have z := Writes.ident D id
  obtain ⟨A,fin,w⟩ := pl.angle z.fst z.snd (isCompact_Icc.prod isCompact_Icc)
  let := fin.fintype
  choose p h using fun a : A =>
    PlaneTest.contains (a.val 0) (a.val.linear (1,0)) (a.val.linear (0,1))
  refine ⟨range p,finite_range _,fun s y hy => ?_⟩
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico s
  obtain ⟨a,i,e⟩ := w (t,squareRead y) ⟨⟨ht.1,ht.2.le⟩,(squareRead_right hy).1⟩
  change F ((t : T),rim (modOne (squareRead y))) = a (t,squareRead y) at e
  rw [squareRead_rim hy] at e
  refine ⟨_,mem_range_self (f := p) ⟨a,i⟩,?_⟩
  rw [e,plane_formula]
  exact h ⟨a,i⟩ _ _

end
end WeakSakuma
end
end

/-! ## RegularPoint -/
section

/-! # A regular point of a disk carried by finitely many affine planes -/
@[expose] public section
namespace WeakSakuma
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def PlaneRegular (P L : Set (AffineSubspace ℝ E)) (x : E) (p : AffineSubspace ℝ E) : Prop :=
  p ∈ P ∧ x ∈ p ∧ (∀ q ∈ P, x ∈ q → q = p) ∧ ∀ l ∈ L, x ∉ l

end WeakSakuma
end
end

/-! ## Saturate -/
section

/-!
# Propagating membership through an affine sign face

From a regular point, the segment to any point obeying the same weak
inequalities stays in the same unique plane and off the marked lines
until its far endpoint. Relative openness and closedness propagate
membership along the segment. A nearby regular point can be chosen
without changing any strict signs, which handles all remaining points.
-/
@[expose] public section
namespace WeakSakuma
open Set Filter Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {P L : Set (AffineSubspace ℝ E)} {J : Type} {test : J → AffineTest E}

private theorem zero_on_half_segment {u v t : ℝ} (lo : 0 ≤ t) (hi : t < 1)
    (pos : 0 ≤ u → 0 ≤ v) (neg : u ≤ 0 → v ≤ 0) :
    (1-t)*u + t*v = 0 ↔ u = 0 := by
  rcases lt_trichotomy u 0 with h|h|h
  · have n := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hi) h)
      (mul_nonpos_of_nonneg_of_nonpos lo (neg h.le))
    exact iff_of_false n.ne h.ne
  · have z := le_antisymm (neg h.le) (pos h.ge)
    simp [z,h]
  · have p := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) h)
      (mul_nonneg lo (pos h.le))
    exact iff_of_false p.ne' h.ne'

/-- On the half-open segment the vanishing tests stay exactly the same.
A dense supply of points where this implies relative openness therefore
suffices for specialization of weak signs throughout the closed set. -/
theorem saturated_of_zero_sets [FiniteDimensional ℝ E] [Finite J] {U : Set E}
    (closed : IsClosed S) (dense : S ⊆ closure (S ∩ U))
    (op : ∀ z ∈ U, ∃ D : Set E, ∀ w,
      (∀ j, (test j).eval w = 0 ↔ (test j).eval z = 0) →
      w ∈ D ∧ (w ∈ S → S ∈ 𝓝[D] w))
    (x : E) (hx : x ∈ S) (y : E)
    (pos : ∀ j, 0 ≤ (test j).eval x → 0 ≤ (test j).eval y)
    (neg : ∀ j, (test j).eval x ≤ 0 → (test j).eval y ≤ 0) : y ∈ S := by
  obtain ⟨z,hz,mem,u⟩ :=
    mem_closure_iff_nhds.mp (dense hx) _ (AffineTest.weak_near test x)
  obtain ⟨D,h⟩ := op z u
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap z y
  have cf : Continuous f := AffineMap.lineMap_continuous
  have path (t : ℝ) (ht : t ∈ Ico 0 1) : f t ∈ D ∧ (f t ∈ S → S ∈ 𝓝[D] (f t)) := by
    apply h
    intro j
    rw [show f t = _ from AffineMap.lineMap_apply_module _ _ t,
      AffineTest.eval_mix _ _ _ (sub_add_cancel _ _)]
    exact zero_on_half_segment ht.1 ht.2 ((pos j) ∘ (hz j).1) ((neg j) ∘ (hz j).2)
  have sub : Icc (0:ℝ) 1 ⊆ f ⁻¹' S := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((closed.preimage cf).inter isClosed_Icc) (by simpa [f] using mem)
    rintro t ⟨m,ht⟩
    have near : ∀ᶠ s in 𝓝[>] t, s ∈ Ico (0:ℝ) 1 :=
      ((show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin).and ((gt_mem_nhds ht.2).filter_mono nhdsWithin_le_nhds)).mono
        fun _ h => ⟨ht.1.trans h.1.le,h.2⟩
    have ct : Tendsto f (𝓝[>] t) (𝓝[D] (f t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cf.continuousWithinAt,near.mono fun _ hs => (path _ hs).1⟩
    exact ct ((path t ht).2 m)
  simpa [f] using sub (right_mem_Icc.mpr zero_le_one)

theorem saturated_of_regular [FiniteDimensional ℝ E] [Fintype J]
    (closed : IsClosed S) (dense : S ⊆ closure {x ∈ S | ∃ p, PlaneRegular P L x p})
    (op : ∀ x ∈ S, ∀ p, PlaneRegular P L x p → S ∈ 𝓝[↑p] x)
    (tests : ∀ a ∈ P ∪ L, ∃ U : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ U, (test j).eval x = 0) :
    ∀ x ∈ S, ∀ y : E,
      (∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y) →
      (∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0) → y ∈ S := by
  intro x hx y pos neg
  refine saturated_of_zero_sets (test := test) (U := {z | ∃ p, PlaneRegular P L z p})
    closed dense ?_ x hx y pos neg
  rintro z ⟨p,hp,hz,uniq,off⟩
  refine ⟨p,fun w zero => ?_⟩
  have same (a) (ha : a ∈ P ∪ L) : w ∈ a ↔ z ∈ a := by
    obtain ⟨U,eq⟩ := tests a ha
    rw [eq,eq]
    exact forall_congr' fun j => forall_congr' fun _ => zero j
  have hw := (same p (.inl hp)).mpr hz
  exact ⟨hw,fun m => op _ m p ⟨hp,hw,
    fun q hq h => uniq q hq ((same q (.inl hq)).mp h),
    fun l hl h => off l hl ((same l (.inr hl)).mp h)⟩⟩

end
end WeakSakuma
end
end

/-! ## ExteriorCells -/
section

/-!
# The compact exterior as a union of closed cells

Points of the open exterior avoiding the wall planes are dense
in the closed exterior. For such a point the entire stratum with
the same vanishing tests misses the boundary. The same continuous
induction as for a flat disk now applies.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Radial
noncomputable section

variable {F : Domain → R3} {S : Set PlaneTest} {x y : R3} {R : ℝ}

theorem outer_tube_closure (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    closure (F '' Tube)ᶜ = (F '' OpenTube)ᶜ := by
  have sub : F '' OpenTube ⊆ F '' Tube :=
    image_mono (fun _ h => (show ‖_‖ < (1:ℝ) from h).le)
  refine Subset.antisymm (closure_minimal (compl_subset_compl.mpr sub)
    (unit_open F cf hi ho).isClosed_compl) ?_
  intro x hx
  obtain ⟨_,_,_,H,c,z,out⟩ := radial_motion F cf hi ho
  let u : Radial.exterior F := ⟨x,hx⟩
  let path : I → R3 := fun t => H (t,u)
  have cont : Continuous path := c.comp (continuous_id.prodMk continuous_const)
  have good : path '' Ioc 0 1 ⊆ (F '' Tube)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact out t ht.1 u
  apply closure_mono good
  apply image_closure_subset_closure_image cont
  refine ⟨0,?_,z u⟩
  rw [closure_Ioc zero_ne_one]
  exact ⟨le_rfl,zero_le_one⟩

theorem exterior_cells (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (hs : S.Finite)
    (cover : ∀ z ∈ F '' Tube, z ∉ F '' OpenTube → ∃ p ∈ S, p.eval z = 0)
    (hx : x ∈ exterior F R) (hy : y ∈ Metric.closedBall (0:R3) R)
    (pos : ∀ p ∈ S, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ S, p.eval x ≤ 0 → p.eval y ≤ 0) :
    y ∈ exterior F R := by
  let := hs.fintype
  have o := (compact_tube.image cf).isClosed.isOpen_compl
  have sub : (F '' Tube)ᶜ ⊆ (F '' OpenTube)ᶜ :=
    compl_subset_compl.mpr (image_mono fun _ h => (show ‖_‖ < (1:ℝ) from h).le)
  refine ⟨hy,saturated_of_zero_sets (test := fun p : S => p.val.toAffineTest)
    (S := (F '' OpenTube)ᶜ) (U := {z | ∀ p ∈ S, p.eval z ≠ 0})
    (unit_open F cf hi ho).isClosed_compl ?_ ?_ x hx.2 y
    (fun p => pos _ p.property) (fun p => neg _ p.property)⟩
  · rw [← outer_tube_closure cf hi ho]
    exact closure_minimal (((PlaneTest.avoid hs).open_subset_closure_inter o).trans
      (closure_mono (inter_subset_inter_left _ subset_closure))) isClosed_closure
  intro z hz
  refine ⟨univ,fun w same => ⟨mem_univ _,fun m => ?_⟩⟩
  have away : w ∉ F '' Tube := by
    intro h
    obtain ⟨p,hp,e⟩ := cover _ h m
    exact hz p hp ((same ⟨p,hp⟩).mp e)
  exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (o.mem_nhds away) sub)

end
end WeakSakuma
end
end

/-! ## HullTests -/
section

/-!
# Finite halfspace tests for a finite convex hull

Lift a point x to (x,1). Adding one ray to a cone eliminates one
nonnegative coefficient. The new inequalities are the original
zero-slope inequalities, the upper bounds against zero and the
comparisons of each lower bound with each upper bound. The proof
also handles hulls of empty sets and hulls of deficient dimension.
-/
@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section

namespace HullTest

variable {F : Type} [AddCommGroup F] [Module ℝ F] {I : Type} [Finite I]

/-- Eliminate a nonnegative coefficient of v by taking the largest
lower bound, allowing zero as a bound. -/
theorem add_ray (p : I → F →ₗ[ℝ] ℝ) (v : F) :
    ∃ (J : Type) (_ : Finite J) (q : J → F →ₗ[ℝ] ℝ), ∀ y : F,
      (∀ j, 0 ≤ q j y) ↔ ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 0 ≤ p i (y - t • v) := by
  let A := {i : I // 0 ≤ p i v}
  let B := {i : I // p i v < 0}
  let q : A ⊕ (A × B) → F →ₗ[ℝ] ℝ :=
    Sum.elim (fun i => p i.val) (fun z =>
      (p z.1.val v) • p z.2.val - (p z.2.val v) • p z.1.val)
  refine ⟨_,inferInstance,q,fun y => ?_⟩
  simp only [map_sub,map_smul,smul_eq_mul,sub_nonneg]
  constructor
  · intro good
    let bound : Option B → ℝ
      | none => 0
      | some j => p j.val y / p j.val v
    obtain ⟨k,best⟩ := Finite.exists_max bound
    refine ⟨bound k,best none,fun i => ?_⟩
    rcases lt_or_ge (p i v) 0 with n|a
    · exact (div_le_iff_of_neg n).mp (best (some ⟨i,n⟩))
    have pos : 0 ≤ p i y := good (.inl ⟨i,a⟩)
    cases k with
    | none =>
      change 0 * _ ≤ _
      rwa [zero_mul]
    | some j =>
      have cmp := good (.inr (⟨i,a⟩,j))
      change 0 ≤ p i v * p j.val y - p j.val v * p i y at cmp
      change (p j.val y / p j.val v) * p i v ≤ p i y
      rw [div_mul_eq_mul_div,div_le_iff_of_neg j.property]
      linarith
  rintro ⟨t,ht,h⟩ (i | ⟨i,j⟩)
  · exact (mul_nonneg ht i.property).trans (h i.val)
  change 0 ≤ p i.val v * p j.val y - p j.val v * p i.val y
  have h₁ := mul_le_mul_of_nonneg_left (h j.val) i.property
  have h₂ := mul_le_mul_of_nonpos_left (h i.val) j.property.le
  linarith

theorem origin [FiniteDimensional ℝ F] :
    ∃ (J : Type) (_ : Finite J) (p : J → F →ₗ[ℝ] ℝ), ∀ y : F, (∀ i, 0 ≤ p i y) ↔ y = 0 := by
  let b := Module.finBasis ℝ F
  let p : Bool × Fin (Module.finrank ℝ F) → F →ₗ[ℝ] ℝ :=
    fun z => if z.1 then b.coord z.2 else - b.coord z.2
  refine ⟨_,inferInstance,p,fun y => ⟨fun h => ?_,?_⟩⟩
  · apply b.ext_elem
    intro i
    have u : 0 ≤ b.coord i y := h (true,i)
    have v : 0 ≤ -(b.coord i y) := h (false,i)
    rw [map_zero]
    exact le_antisymm (neg_nonneg.mp v) u
  rintro rfl i
  rw [map_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneous form of the hull. -/
def Fits (s : Set E) (y : E × ℝ) :=
  y = 0 ∨ ∃ (x : E) (r : ℝ), x ∈ convexHull ℝ s ∧ 0 < r ∧ y = r • (x,(1:ℝ))

theorem fits_insert {s : Set E} {z : E × ℝ} (hz : Fits s z) (v : E)
    {t : ℝ} (ht : 0 ≤ t) : Fits (insert v s) (z + t • (v,1)) := by
  have m : v ∈ convexHull ℝ (insert v s) := subset_convexHull ℝ _ (mem_insert _ _)
  rcases hz with rfl|⟨x,r,hx,hr,rfl⟩
  · rw [zero_add]
    rcases ht.eq_or_lt with e|p
    · exact .inl (by rw [← e,zero_smul])
    exact .inr ⟨v,t,m,p,rfl⟩
  have h : 0 < r + t := add_pos_of_pos_of_nonneg hr ht
  have a : x ∈ convexHull ℝ (insert v s) := convexHull_mono (subset_insert _ _) hx
  have eq : r / (r+t) + t / (r+t) = 1 := by rw [← add_div,div_self h.ne']
  have mem := (convex_convexHull ℝ (insert v s)) a m (div_nonneg hr.le h.le)
    (div_nonneg ht h.le) eq
  refine .inr ⟨_,r+t,mem,h,Prod.ext ?_ ?_⟩
  · change r • x + t • v = (r+t) • ((r/(r+t)) • x + (t/(r+t)) • v)
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']
  · change r*1+t*1 = (r+t)*1
    simp

variable [FiniteDimensional ℝ E]

theorem homogeneous (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Finite J) (p : J → (E × ℝ) →ₗ[ℝ] ℝ),
      (∀ x ∈ s, ∀ i, 0 ≤ p i (x,1)) ∧ (∀ y, (∀ i, 0 ≤ p i y) → Fits s y) := by
  induction s,fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨J,fin,p,h⟩ := origin (F := E × ℝ)
    exact ⟨J,fin,p,by simp,fun y a => .inl ((h y).mp a)⟩
  | @insert v s _ _ ih =>
    obtain ⟨I,fin,p,base,suff⟩ := ih
    obtain ⟨J,fin',q,hq⟩ := add_ray p (v,(1:ℝ))
    refine ⟨J,fin',q,?_,fun y e => ?_⟩
    · rintro x (rfl|m)
      · exact (hq _).mpr ⟨1,zero_le_one,by simp⟩
      exact (hq _).mpr ⟨0,le_rfl,by simpa using base x m⟩
    obtain ⟨t,ht,good⟩ := (hq _).mp e
    simpa only [sub_add_cancel] using fits_insert (suff _ good) v ht

theorem criterion (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Finite J) (p : J → (E × ℝ) →ₗ[ℝ] ℝ),
      ∀ x, x ∈ convexHull ℝ s ↔ ∀ i, 0 ≤ p i (x,1) := by
  obtain ⟨J,fin',p,accept,inside⟩ := homogeneous s fin
  refine ⟨J,fin',p,fun x => ⟨fun hx i => ?_,fun h => ?_⟩⟩
  · have conv : Convex ℝ {y : E | 0 ≤ p i (y,1)} := by
      intro y hy z hz a b ha hb ab
      change 0 ≤ p i (a • y + b • z,1)
      have eq : (a • y + b • z,(1:ℝ)) = a • (y,(1:ℝ)) + b • (z,(1:ℝ)) :=
        Prod.ext rfl (by simp [ab])
      rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
    exact convexHull_min (fun y h => accept y h i) conv hx
  rcases inside _ h with bad|⟨v,t,hv,_,eq⟩
  · exact False.elim (one_ne_zero (congrArg Prod.snd bad))
  have e : 1 = t := by simpa using congrArg Prod.snd eq
  have xv : x = v := by simpa [← e] using congrArg Prod.fst eq
  exact xv.symm ▸ hv

end HullTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Closed affine halfspaces describing the hull exactly, in the
original ambient space. No auxiliary coordinates remain. -/
theorem hull_halfspaces (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest E),
      ∀ x, x ∈ convexHull ℝ s ↔ ∀ i, 0 ≤ (p i).eval x := by
  obtain ⟨J,_,w,cut⟩ := HullTest.criterion s fin
  let p (i : J) : AffineTest E :=
    ⟨(w i).comp (LinearMap.inl ℝ E ℝ),- w i (0,1)⟩
  have eq (i) (x : E) : (p i).eval x = w i (x,1) := by
    change w i (x,0) - -w i (0,1) = w i (x,1)
    rw [sub_neg_eq_add,← map_add]
    simp
  refine ⟨J,Fintype.ofFinite J,p,fun x => ?_⟩
  simp only [eq,cut]

end
end WeakSakuma
end
end

/-! ## CommonCells -/
section

/-!
# Common sign cells for two finite unions of convex hulls

Concatenate the halfspace descriptions of all pieces. Keeping the weak
signs of a point then keeps every piece containing it. The same holds
after appending an arbitrary finite list of further affine tests.
-/
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One family of tests suffices for an entire finite union. -/
theorem union_tests {M : Set E} {k : ℕ} (m : FiniteHulls M k) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest E),
      ∀ x ∈ M, ∀ y : E, (∀ i, 0 ≤ (p i).eval x → 0 ≤ (p i).eval y) → y ∈ M := by
  classical
  obtain ⟨S,fin,small,rfl⟩ := m
  letI : Fintype S := fin.fintype
  choose J inst p hp using fun s : S => hull_halfspaces s.val (small _ s.property).1
  letI : ∀ s, Fintype (J s) := inst
  refine ⟨Σ s, J s,inferInstance,fun z => p z.1 z.2,?_⟩
  intro x hx y pos
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp hx
  let a : S := ⟨s,hs⟩
  exact mem_iUnion₂.mpr ⟨s,hs,(hp a y).mpr (fun j => pos ⟨a,j⟩ ((hp a x).mp h j))⟩

/-- Include any additional tests, for example those separating a collar. -/
theorem hull_cells {M : Set E} {k : ℕ} (cm : IsCompact M) (m : FiniteHulls M k)
    {K : Type} [Fintype K] (extra : K → AffineTest E) :
    ∃ (J : Type) (_ : Fintype J) (A : FiniteCells E J), A.region = M ∧ ∀ k, extra k ∈ range A.test := by
  obtain ⟨I,_,p,hp⟩ := union_tests m
  exact ⟨I ⊕ K,inferInstance,⟨Sum.elim p extra,M,cm,
    fun x hx y pos _ => hp x hx y (fun i => pos (.inl i))⟩,rfl,fun k => ⟨.inr k,rfl⟩⟩

/-- Mark a finite union of hulls on any region already described by sign tests. -/
theorem FiniteCells.mark_hulls {I : Type} [Fintype I] (A : FiniteCells E I)
    {N : Set E} {k : ℕ} (n : FiniteHulls N k) :
    ∃ (J : Type) (_ : Fintype J) (B : FiniteCells E J), B.region = A.region ∧
      (∀ x ∈ N, ∀ y, B.label x ⊆ B.label y → y ∈ N) ∧ range A.test ⊆ range B.test := by
  obtain ⟨L,_,q,hq⟩ := union_tests n
  let B : FiniteCells E (I ⊕ L) := ⟨Sum.elim A.test q,A.region,A.compact,
    fun x hx y p m => A.saturated x hx y (fun i => p (.inl i)) (fun i => m (.inl i))⟩
  refine ⟨_,inferInstance,B,rfl,fun x hx y h => hq x hx y fun i => (B.sub_iff.mp h).1 (.inr i),?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨.inl i,rfl⟩

theorem FiniteCells.parametrization {J X : Type} [Fintype J] [TopologicalSpace X]
    (A : FiniteCells E J) {d : X → E} (ed : Topology.IsEmbedding d) (reg : A.region = range d) :
    ∃ e : ↥A.K.points ≃ₜ X, ∀ x, d (e x) = A.point x.val := by
  let u := A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr (A.realize_range.trans reg))
  exact ⟨u.trans ed.toHomeomorph.symm,fun x =>
    congrArg Subtype.val (ed.toHomeomorph.apply_symm_apply (u x))⟩

end
end WeakSakuma
end
end

/-! ## ArrBox -/
section

/-!
# A finite plane arrangement for the box exterior

Add the six coordinate planes defining the closed box. Passage to a
subface preserves membership of the closed box and also preserves its
boundary. The corresponding statements for the tube use the affine
planes through the pieces of its rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Metric
noncomputable section

namespace BoxPlanes

def xFace (r : ℝ) : AffineTest R3 := ⟨Ambient.p₁,r⟩
def yFace (r : ℝ) : AffineTest R3 := ⟨Ambient.p₂,r⟩
def zFace (r : ℝ) : AffineTest R3 := ⟨Ambient.p₃,r⟩

def faces (r : ℝ) : Set (AffineTest R3) :=
  {xFace r,xFace (-r),yFace r,yFace (-r),zFace r,zFace (-r)}

theorem finite (r : ℝ) : (faces r).Finite := by simp [faces]

theorem transfer {x y : R3} {r : ℝ}
    (pos : ∀ p ∈ faces r, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ faces r, p.eval x ≤ 0 → p.eval y ≤ 0) :
    x ∈ closedBall (0:R3) r → y ∈ closedBall (0:R3) r := by
  have bounds {a b : ℝ} (lo : 0 ≤ a-(-r) → 0 ≤ b-(-r))
      (hi : a-r ≤ 0 → b-r ≤ 0) : |a| ≤ r → |b| ≤ r := by
    simp only [abs_le,sub_nonneg,sub_nonpos] at *
    exact fun h => ⟨lo h.1,hi h.2⟩
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  intro h
  exact ⟨bounds (pos (xFace (-r)) (by simp [faces])) (neg (xFace r) (by simp [faces])) h.1,
    bounds (pos (yFace (-r)) (by simp [faces])) (neg (yFace r) (by simp [faces])) h.2.1,
    bounds (pos (zFace (-r)) (by simp [faces])) (neg (zFace r) (by simp [faces])) h.2.2⟩

end BoxPlanes
open BoxPlanes

variable {F : Domain → R3}

/-- Include the halfspaces of each marked hull alongside the planes
of the wall and the box. The hulls then remain closed under taking faces. -/
theorem exterior_arrangement_from_boundary (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (wall : ∃ S : Set PlaneTest, S.Finite ∧
      ∀ x ∈ F '' Tube, x ∉ F '' OpenTube → ∃ p ∈ S, p.eval x = 0) (R : ℝ)
    {M : Set R3} {k : ℕ} (poly : FiniteHulls M k) :
    ∃ (J : Type) (_ : Fintype J) (A : FiniteCells R3 J), A.region = exterior F R ∧
      ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M := by
  obtain ⟨S,hs,cover⟩ := wall
  let := hs.fintype
  let := (finite R).fintype
  let A : FiniteCells R3 (↥S ⊕ ↥(faces R)) := {
    test := Sum.elim (fun s => s.val.toAffineTest) Subtype.val
    region := exterior F R
    compact := (isCompact_closedBall _ _).diff (unit_open F cf hi ho)
    saturated := by
      intro x hx y pos neg
      have box := transfer (x := x) (y := y) (r := R)
        (fun q m => pos (.inr ⟨q,m⟩)) (fun q m => neg (.inr ⟨q,m⟩))
      exact exterior_cells cf hi ho hs cover hx (box hx.1)
        (fun q m => pos (.inl ⟨q,m⟩)) (fun q m => neg (.inl ⟨q,m⟩)) }
  obtain ⟨J,fj,B,reg,mark,_⟩ := A.mark_hulls poly
  exact ⟨J,fj,B,reg,mark⟩

end
end WeakSakuma
end
end

/-! ## Polygonal -/
section

/-! Finite unions of closed line segments in three-space. -/

@[expose] public section
namespace WeakSakuma
open Set

def Polygonal (S : Set R3) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a b : ι → R3), S = ⋃ i, segment ℝ (a i) (b i)

theorem Polygonal.segment (a b : R3) : Polygonal (_root_.segment ℝ a b) :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => b, (iUnion_const _).symm⟩

theorem Polygonal.union {S T : Set R3} (h : Polygonal S) (g : Polygonal T) :
    Polygonal (S ∪ T) := by
  obtain ⟨ι,_,a,b,rfl⟩ := h
  obtain ⟨κ,_,u,v,rfl⟩ := g
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim a u,Sum.elim b v,?_⟩
  rw [iUnion_sum]
  rfl

theorem Polygonal.empty : Polygonal ∅ :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp⟩

end WeakSakuma
end
end

/-! ## Intrexagon.PolyBranch -/
section

/-! # Active affine formulas
At any point only the formulas correct there can occur sufficiently near
that point. Inside any open patch a single formula holds on an open patch. -/
@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {U D : Set X} {f : X → Y} {x : X} {A : Set (X →ᵃ[ℝ] Y)}

theorem active [FiniteDimensional ℝ X] (c : ContinuousOn f U) (i : x ∈ U) (fin : A.Finite) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ A, y ∈ U → f y = a y → f x = a x := by
  apply fin.eventually_all.mpr
  intro a _
  by_cases n : f x = a x
  · exact Eventually.of_forall fun _ _ _ => n
  have t : ∀ᶠ y in 𝓝[U] x, f y ≠ a y :=
    ((c x i).sub a.continuous_of_finiteDimensional.continuousWithinAt).eventually_ne
      (sub_ne_zero.mpr n) |>.mono fun _ h => sub_ne_zero.mp h
  exact (eventually_nhdsWithin_iff.mp t).mono fun _ h m e => (h m e).elim

theorem branch_of_finite [FiniteDimensional ℝ X] (c : ContinuousOn f D)
    (o : IsOpen D) (m : D.Nonempty) (fin : A.Finite)
    (w : ∀ y ∈ D, ∃ a ∈ A, f y = a y) :
    ∃ a ∈ A, ∃ B ⊆ D, IsOpen B ∧ B.Nonempty ∧ EqOn f a B := by
  -- Choose a point where the set of applicable formulas is minimal.
  -- Nearby there can be no new formula, hence none can disappear.
  let S (x : X) := {a ∈ A | f x = a x}
  have h : (S '' D).Finite := fin.powerset.subset (image_subset_iff.mpr fun _ _ => sep_subset ..)
  obtain ⟨x,hx,least⟩ := h.exists_minimalFor' S D m
  obtain ⟨a,ha,e⟩ := w x hx
  obtain ⟨B,p,q,r⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) (active c hx fin))
  refine ⟨a,ha,B,p.trans inter_subset_left,q,⟨x,r⟩,?_⟩
  intro y hy
  obtain ⟨u,v⟩ := p hy
  have j : S y ⊆ S x := fun b hb => ⟨hb.1,v b hb.1 u hb.2⟩
  exact (show a ∈ S y from least u j (show a ∈ S x from ⟨ha,e⟩)).2

theorem Form.branch [FiniteDimensional ℝ X] (p : Form U f) (c : ContinuousOn f U)
    (o : IsOpen D) (m : D.Nonempty) (s : D ⊆ U) :
    ∃ a : X →ᵃ[ℝ] Y, ∃ B ⊆ D, IsOpen B ∧ B.Nonempty ∧ EqOn f a B := by
  obtain ⟨A,t,w⟩ := p
  obtain ⟨a,_,h⟩ := branch_of_finite (c.mono s) o m t fun x l => w x (s l)
  exact ⟨a,h⟩

theorem affine_inj {a : X →ᵃ[ℝ] Y} (i : InjOn a D) (m : D ∈ 𝓝 x) : Injective a := by
  intro u v e
  have t (y : X) : ∀ᶠ s : ℝ in 𝓝 0, AffineMap.lineMap x y s ∈ D :=
    (AffineMap.lineMap_continuous.tendsto' 0 x (AffineMap.lineMap_apply_zero x y)).eventually m
  obtain ⟨s,h,k,l⟩ := ((t u).and (t v)).exists_gt
  have eq := i k l (by rw [a.apply_lineMap,a.apply_lineMap,e])
  exact AffineMap.homothety_injective x h.ne' eq

end
end Tame.Poly
end
end

/-! ## PolyImage -/
section

/-!
# A continuous affine selection on an interval has polygonal image

Two distinct affine maps from the line agree at most once. Cut at
these finitely many possible changes. On an open interval between cuts,
the closed equality sets are disjoint, so one covers it. Continuity
supplies both endpoints.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tame.Poly
noncomputable section

theorem Polygonal.iUnion {ι : Type} [Finite ι] (S : ι → Set R3)
    (h : ∀ i, Polygonal (S i)) : Polygonal (⋃ i, S i) := by
  have aux (s : Set ι) (fin : s.Finite) : Polygonal (⋃ i ∈ s, S i) := by
    induction s,fin using Set.Finite.induction_on with
    | empty => simpa using Polygonal.empty
    | @insert i s _ _ ih =>
      rw [biUnion_insert]
      exact (h i).union ih
  simpa using aux univ finite_univ

theorem affine_line_ext {f g : ℝ →ᵃ[ℝ] R3} {x y : ℝ} (hx : f x = g x) (hy : f y = g y)
    (n : x ≠ y) : f = g := by
  ext z : 1
  have e : AffineMap.lineMap x y ((z-x)/(y-x)) = z := by
    rw [AffineMap.lineMap_apply_module',smul_eq_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr n.symm),
      sub_add_cancel]
  rw [← e,f.apply_lineMap,g.apply_lineMap,hx,hy]

theorem polygonal_interval {f : ℝ → R3} (p : Form (Icc 0 1) f) (c : Continuous f) :
    Polygonal (f '' Icc 0 1) := by
  obtain ⟨A,fin,w⟩ := p
  let C := ⋃ a ∈ A, ⋃ b ∈ A, {t | a t = b t ∧ a ≠ b}
  have fc : C.Finite := by
    refine fin.biUnion fun a _ => fin.biUnion fun b _ => Set.Subsingleton.finite ?_
    exact fun x hx y hy => by_contra fun n => hx.2 (affine_line_ext hx.1 hy.1 n)
  suffices cut : ∀ B : Set ℝ, B.Finite → ∀ s u : ℝ, s < u → Icc s u ⊆ Icc (0:ℝ) 1 →
      (∀ t ∈ Ioo s u, t ∈ C → t ∈ B) → Polygonal (f '' Icc s u) from
    cut C fc 0 1 zero_lt_one Subset.rfl fun _ _ h => h
  intro B h
  induction B,h using Set.Finite.induction_on with
  | @insert x B _ _ ih =>
    intro s u su sub h
    by_cases m : x ∈ Ioo s u
    · rw [← Icc_union_Icc_eq_Icc m.1.le m.2.le,image_union]
      exact (ih s x m.1 ((Icc_subset_Icc_right m.2.le).trans sub) fun t ht e =>
        (h t ⟨ht.1,ht.2.trans m.2⟩ e).resolve_left ht.2.ne).union
        (ih x u m.2 ((Icc_subset_Icc_left m.1.le).trans sub) fun t ht e =>
          (h t ⟨m.1.trans ht.1,ht.2⟩ e).resolve_left ht.1.ne')
    exact ih s u su sub fun t ht e => (h t ht e).resolve_left (ne_of_mem_of_not_mem ht m)
  | empty =>
    intro s u su sub h
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr su
    obtain ⟨a,ma,e⟩ := w x (sub (Ioo_subset_Icc_self hx))
    let E (b : ℝ →ᵃ[ℝ] R3) := {t | f t = b t}
    have cl (b) : IsClosed (E b) := isClosed_eq c b.continuous_of_finiteDimensional
    let V := ⋃ b ∈ A \ {a}, E b
    have all : Ioo s u ⊆ E a := by
      have cover : Ioo s u ⊆ E a ∪ V := by
        intro t ht
        obtain ⟨b,k,r⟩ := w t (sub (Ioo_subset_Icc_self ht))
        by_cases d : b = a
        · exact Or.inl (d ▸ r)
        exact Or.inr (mem_biUnion ⟨k,d⟩ r)
      intro y hy
      by_contra no
      obtain ⟨t,ht,l,r⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo (E a) V
        (cl a) ((fin.sdiff).isClosed_biUnion fun b _ => cl b) cover
        ⟨x,hx,e⟩ ⟨y,hy,(cover hy).resolve_left no⟩
      obtain ⟨b,mb,hb⟩ := mem_iUnion₂.mp r
      exact h t ht (mem_biUnion mb.1 (mem_biUnion ma ⟨hb.symm.trans l,mb.2⟩))
    have eq := closure_minimal all (cl a)
    rw [closure_Ioo su.ne] at eq
    rw [image_congr (show EqOn f a (Icc s u) from fun _ t => eq t),
      ← segment_eq_Icc su.le,image_segment]
    exact Polygonal.segment _ _

end
end WeakSakuma
end
end

/-! ## MarkedExterior -/
section

/-! Unwrapping one circuit of a polygonal rim. -/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tame.Poly
noncomputable section

theorem rim_polygon {d : Plane → R3} (p : Form (range rim) d) (c : Continuous (d ∘ rim)) :
    Polygonal (range (d ∘ rim)) := by
  have e : (d ∘ rim ∘ modOne) '' Icc (0:ℝ) 1 = range (d ∘ rim) := by
    refine subset_antisymm ((image_subset_range _ _).trans (range_comp_subset_range modOne (d ∘ rim))) ?_
    rintro _ ⟨s,rfl⟩
    obtain ⟨t,h,rfl⟩ := AddCircle.eq_coe_Ico s
    exact ⟨t,⟨h.1,h.2.le⟩,rfl⟩
  rw [← e]
  exact polygonal_interval (p.comp rim_unit fun _ _ => mem_range_self _) (c.comp modOne_cont)

end
end WeakSakuma
end
end

/-! ## MarkedComplex -/
section

/-! # Cover a polygonal mark by two-point convex hulls. -/
@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section

theorem Polygonal.hulls {M : Set R3} (poly : Polygonal M) : FiniteHulls M 2 := by
  obtain ⟨ι,inst,a,b,rfl⟩ := poly
  refine ⟨range (fun i => ({a i,b i} : Set R3)),finite_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨by simp,by simpa using ncard_insert_le (a i) {b i}⟩
  simp only [biUnion_range,convexHull_pair]

end
end WeakSakuma
end
end

/-! ## MarkedTower -/
section

/-!
# An exterior triangulation containing the prescribed slope

The order complex of sign faces realizes the entire exterior. The
slope is a full subcomplex of dimension at most one. No triangulation,
choice of edge links or boundary atlas is required as input.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R}

structure Presentation.Adapted (P : Presentation F R) (m : ℤ) : Prop where
  affine : ∃ v : P.V → R3, ∀ x, P.e x = ∑ i, x.val i • v i
  links : Frontier.EdgeLinks P.K P.openPartᶜ
  graph : ∃ W : Set P.V, ∀ x, P.e x ∈ range (slope F m) ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  small : ∀ x, P.e x ∈ range (slope F m) → ({i | x.val i ≠ 0} : Set P.V).ncard ≤ 2

theorem Presentation.Adapted.faces (ad : P.Adapted m) (x y : ↥P.K.points)
    (p : P.e x ∈ range (slope F m)) (sub : ∀ v, x.val v = 0 → y.val v = 0) :
    P.e y ∈ range (slope F m) := by
  obtain ⟨_,g⟩ := ad.graph
  exact (g y).mpr (fun v hv => (g x).mp p v (mt (sub v) hv))

namespace Presentation.Rise
variable (H : P.Rise f)

theorem atlas (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (big : F '' Tube ⊆ Metric.ball (0:R3) R)
    (ad : P.Adapted m) : HasBoundaryCharts H.interiorSetᶜ :=
  H.L.boundary_charts H.last.full H.last.tracks H.r
    (StarGraph.large_coordinate H.L.pos (by norm_num) P.dim)
    (P.boundary_charts cf hi ho big) ad.links.charts

end Presentation.Rise

end
end WeakSakuma
end
end

/-! ## MarkConnected -/
section

/-!
# The distinguished lift of the slope

Lift the projection of a connected set along the embedded slope.
It agrees with the inclusion at one point, hence everywhere by local
injectivity of the tower projection.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Topology Function Filter Radial
noncomputable section

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem connected_mark (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    {S : Set H.B.X} (conn : IsPreconnected S) (meets : (S ∩ range H.curve).Nonempty)
    (maps : MapsTo (P.e ∘ H.r.q) S (range (slope F m))) : S ⊆ range H.curve := by
  let q := P.e ∘ H.r.q
  have rim (t) : q (H.curve t) = slope F m t := (H.down_disk _).trans (h.boundary t)
  choose g hg using fun x : S => maps x.property
  have eq : slope F m ∘ g = q ∘ Subtype.val := funext hg
  have cg : Continuous g := em.isEmbedding.continuous_iff.mpr
    (eq.symm ▸ (P.emb.continuous.comp H.r.cont).comp continuous_subtype_val)
  obtain ⟨_,hx,t,rfl⟩ := meets
  let x : S := ⟨H.curve t,hx⟩
  have atx : g x = t := em.injective ((hg x).trans (rim t))
  let _ := isPreconnected_iff_preconnectedSpace.mp conn
  have inj := (H.L.locally_injective H.last.full H.last.tracks H.r).comp_left P.emb.injective
  have same : H.curve ∘ g = Subtype.val :=
    (T2Space.isSeparatedMap q).eq_of_comp_eq inj ((H.embedded h em).continuous.comp cg)
      continuous_subtype_val (funext fun y => (rim (g y)).trans (hg y)) x (congrArg H.curve atx)
  exact fun y hy => ⟨g ⟨y,hy⟩,congrFun same ⟨y,hy⟩⟩

end
end WeakSakuma.Presentation.Rise
end
end

/-! ## LiftedMark -/
section

/-!
# The marked terminal curve is polygonal

On a lifted patch take the support of a marked point, then truncate
that face by the patch inequality. Every point of this cell projects
into the marked subcomplex. The cell is connected and meets the chosen
lift, so it lies wholly in that lift.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial StarGraph
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_hulls {ι : Type} {s : ι → Set E} {C : Set ι} {k : ℕ} {M : Set E}
    (f : C.Finite) (b : ∀ i ∈ C, (s i).Finite ∧ (s i).ncard ≤ k)
    (e : M = ⋃ i ∈ C, convexHull ℝ (s i)) : FiniteHulls M k := by
  refine ⟨s '' C,f.image s,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact b i hi
  rw [e,biUnion_image]

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

abbrev Space := (P.V → ℝ) × (Fin H.n → ℝ)
abbrev embed : H.B.X → H.Space := H.L.coordinates H.r

theorem embed_closed : IsClosedEmbedding H.embed :=
  H.L.coordinates_embedding H.last.full H.last.tracks H.r (by norm_num) P.dim

/-- Use the same truncated face at a point of the tower and at a point
on the lifted slope. For the slope the face stays in the chosen lift by
connectedness, since its projection uses only vertices of the old face. -/
theorem cell_hulls {Z : Set H.B.X} {k : ℕ}
    (dim : ∀ z ∈ Z, ({v | (H.r.q z).val v ≠ 0} : Set P.V).ncard ≤ k)
    (whole : ∀ z ∈ Z, ∀ S, IsPreconnected S → z ∈ S →
      (∀ y ∈ S, ∀ v, (H.r.q z).val v = 0 → (H.r.q y).val v = 0) → S ⊆ Z) :
    FiniteHulls (H.embed '' Z) k := by
  classical
  have small : (1/8:ℝ) < 1/4 := by norm_num
  let F := H.L.linearCopy H.B
  let verts (p : Fin H.n × Set P.V) := (F p.1 ∘ corner (H.L.v p.1) (1/8)) '' p.2
  let C := {p : Fin H.n × Set P.V | p.2.ncard ≤ k ∧ convexHull ℝ (verts p) ⊆ H.embed '' Z}
  refine finite_hulls (C := C) (s := verts) (toFinite C)
    (fun p hp => ⟨(toFinite _).image _,(ncard_image_le (toFinite _)).trans hp.1⟩) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨j,hj⟩ := H.L.piece_cover H.last.full z
    let x := H.r.q z
    let s := {v | x.val v ≠ 0}
    let U := truncated (H.L.v j) (1/8) s
    have eq : convexHull ℝ (verts (j,s)) = F j '' U := by
      rw [show U = _ from truncated_hull _ _ _ H.L.pos.le (by norm_num)
        (show H.L.v j ∈ s from (H.L.piece_sub H.r j hj).1.ne'),
        LinearMap.image_convexHull,image_image]
      rfl
    have mem : H.embed z ∈ F j '' U :=
      ⟨x.val,⟨P.K.nonneg _ x.property,P.K.total _ x.property,fun _ h => not_not.mp h,
        H.L.projected H.r hj⟩,(H.L.linear_on_piece H.last.tracks H.r small P.dim hj).symm⟩
    refine mem_iUnion₂.mpr ⟨(j,s),⟨dim z hz,?_⟩,eq.symm ▸ mem⟩
    rw [eq]
    have sub : F j '' U ⊆ range H.embed := by
      rintro _ ⟨u,⟨un,ut,us,uv⟩,rfl⟩
      have hu := P.K.face _ x.property u un ut (fun v hv => us v (fun h => h hv))
      have patch : (⟨u,hu⟩ : P.K.points) ∈ H.L.patch j := uv
      rw [← H.L.piece_target H.r j] at patch
      obtain ⟨q,hq,e⟩ := patch
      exact ⟨q,(H.L.linear_on_piece H.last.tracks H.r small P.dim hq).trans
        (congrArg (F j) (congrArg Subtype.val e))⟩
    let S := H.embed ⁻¹' (F j '' U)
    have im : H.embed '' S = F j '' U := image_preimage_eq_of_subset sub
    have conn : IsPreconnected S := H.embed_closed.isEmbedding.isInducing.isPreconnected_image.mp
      (by rw [im]; exact ((convex_truncated _ _ _).linear_image (F j)).isPreconnected)
    rw [← im]
    apply image_mono (whole z hz S conn mem ?_)
    rintro y ⟨u,hu,e⟩ v hv
    have e' : u = (H.r.q y).val := congrArg Prod.fst e
    rw [← e']
    exact hu.2.2.1 v (fun n => n hv)
  intro y hy
  obtain ⟨p,hp,e⟩ := mem_iUnion₂.mp hy
  exact hp.2 e

end Presentation.Rise
end
end WeakSakuma
end
end

/-! ## TerminalBoundary -/
section

/-!
# Boundary of the terminal space in the lifted coordinates

The first coordinates detect the original boundary. The second
coordinates detect the new boundary where every lifted patch through
the point has its label exactly at the truncation threshold.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial
noncomputable section

namespace StarGraph
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n : ℕ} (L : StarGraph K f a n) {B : Stage ↥L.block}

theorem coordinate_strict (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) (i : Fin n) :
    a < (L.coordinates r x).2 i ↔ x ∈ L.piece B i ∧ a < (r.q x).val (L.v i) := by
  classical
  by_cases h : x ∈ L.enlarged r i
  · simp only [coordinates,if_pos h]
    obtain ⟨j,hj⟩ := L.piece_cover full x
    exact ⟨fun lt => ⟨L.mem_piece_of_meet tr r (h.2 j hj) hj lt.le,lt⟩,And.right⟩
  have hx : x ∉ L.piece B i := fun hi => h (L.piece_sub r i hi)
  simp [coordinates,h,hx,L.pos.not_gt]

end StarGraph

namespace Presentation.Rise
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    (H : P.Rise f)

theorem terminal_boundary (x : H.B.X) :
    x ∈ H.interiorSetᶜ ↔ H.r.q x ∈ P.openPartᶜ ∨ ∀ i, (H.L.coordinates H.r x).2 i ≤ 1/8 := by
  have reg := H.L.regular_iff H.last.full H.last.tracks H.r
    (StarGraph.large_coordinate H.L.pos (by norm_num) P.dim) x
  have strict := H.L.coordinate_strict H.last.full H.last.tracks H.r x
  have interior_iff : x ∈ H.interiorSet ↔ H.r.q x ∈ P.openPart ∧
      ∃ i, 1/8 < (H.L.coordinates H.r x).2 i :=
    and_congr Iff.rfl (reg.trans (exists_congr (fun i => (strict i).symm)))
  rw [mem_compl_iff,interior_iff,not_and_or]
  simp only [mem_compl_iff,not_exists,not_lt]
  rfl

theorem terminal_boundary_mono
    (face : ∀ x y : ↥P.K.points, x ∈ P.openPartᶜ →
      (∀ i, x.val i = 0 → y.val i = 0) → y ∈ P.openPartᶜ)
    (x y : H.B.X) (bd : x ∈ H.interiorSetᶜ)
    (base : ∀ i, (H.L.coordinates H.r x).1 i = 0 → (H.L.coordinates H.r y).1 i = 0)
    (tie : ∀ i, (H.L.coordinates H.r x).2 i ≤ 1/8 → (H.L.coordinates H.r y).2 i ≤ 1/8) :
    y ∈ H.interiorSetᶜ := by
  apply (H.terminal_boundary y).mpr
  rcases (H.terminal_boundary x).mp bd with old|new
  · exact Or.inl (face _ _ old base)
  exact Or.inr (fun i => tie i (new i))

end Presentation.Rise
end
end WeakSakuma
end
end

/-! ## TerminalCells -/
section

/-!
# Compatible coordinates for the last level, boundary and lifted curve

The second block of coordinates distinguishes sheets of the projection.
On the new boundary no entry of this block exceeds the truncation value.
Adding those tests and the zero coordinates of the first block therefore
ensures the boundary is a union of closed sign faces.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial
noncomputable section

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem region_hulls : FiniteHulls (range H.embed) 4 := by
  rw [← image_univ]
  exact H.cell_hulls (fun z _ => P.dim _ (H.r.q z).property) (fun _ _ _ _ _ _ => subset_univ _)

theorem curve_hulls (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (ad : P.Adapted m) : FiniteHulls (H.embed '' range H.curve) 2 := by
  have marked (z) (hz : z ∈ range H.curve) : P.e (H.r.q z) ∈ range (slope F m) := by
    obtain ⟨t,rfl⟩ := hz
    exact ⟨t,((H.down_disk (diskBoundary t)).trans (h.boundary t)).symm⟩
  exact H.cell_hulls (fun z hz => ad.small _ (marked z hz)) fun z hz _ conn mem sub =>
    H.connected_mark h em conn ⟨z,mem,hz⟩ (fun _ hy => ad.faces _ _ (marked z hz) (sub _ hy))

def supplementary : P.V ⊕ Fin H.n → AffineTest H.Space
  | .inl i => ⟨(LinearMap.proj i).comp (LinearMap.fst ℝ _ _),0⟩
  | .inr j => ⟨(LinearMap.proj j).comp (LinearMap.snd ℝ _ _),1/8⟩

theorem boundary_closed_faces (ad : P.Adapted m) {J : Type} [Fintype J]
    (A : FiniteCells H.Space J) (reg : A.region = range H.embed)
    (extra : ∀ k, H.supplementary k ∈ range A.test) :
    ∀ x ∈ H.embed '' H.interiorSetᶜ, ∀ y, A.label x ⊆ A.label y →
      y ∈ H.embed '' H.interiorSetᶜ := by
  rintro _ ⟨x,hx,rfl⟩ y sub
  obtain ⟨pos,neg⟩ := A.sub_iff.mp sub
  have hy := A.saturated _ (show H.embed x ∈ A.region by rw [reg]; exact mem_range_self x) y pos neg
  rw [reg] at hy
  obtain ⟨z,rfl⟩ := hy
  have le (k) : (H.supplementary k).eval (H.embed x) ≤ 0 →
      (H.supplementary k).eval (H.embed z) ≤ 0 := by
    obtain ⟨j,e⟩ := extra k
    rw [← e]
    exact neg j
  refine ⟨z,H.terminal_boundary_mono ad.links.closedFace x z hx ?_ ?_,rfl⟩
  · intro i eq
    have zero : (H.embed x).1 i - 0 ≤ 0 := (sub_nonpos.mpr eq.le)
    exact (sub_nonpos.mp (le (.inl i) zero)).antisymm (P.K.nonneg _ (H.r.q z).property i)
  · intro j t
    exact sub_nonpos.mp (le (.inr j) (sub_nonpos.mpr t))

/-- A simultaneous triangulation in the coordinates of the finite tower.
The two marked subsets are full subcomplexes. Every vertex occurs. -/
structure Triangulation where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  e : ↥K.points ≃ₜ H.B.X
  vertices : ∀ i, ∃ x : ↥K.points, 0 < x.val i
  project_cells : ∃ v : V → R3, ∀ x, P.e (H.r.q (e x)) = ∑ i, x.val i • v i
  dim : ∀ x : ↥K.points, ({i | x.val i ≠ 0} : Set V).ncard ≤ 4
  boundary : ∃ W : Set V, ∀ x, e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  marked : ∃ W : Set V, ∀ x, e x ∈ range H.curve ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  mdim : ∀ x, e x ∈ range H.curve → ({i | x.val i ≠ 0} : Set V).ncard ≤ 2

attribute [instance] Triangulation.finite

end Presentation.Rise
end
end WeakSakuma
end
end

/-! ## CycleRealize -/
section

/-!
# Polygonal realizations of the oriented walks

Keep one direction of each walk. Its list of edges gives both the
embedded circle and its finite segment description. The selected edges
are closed under continuation and contain no reversed pair.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Segments (B : Set E) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a b : J → E), B = ⋃ j, segment ℝ (a j) (b j)

open scoped Classical

theorem Segments.hulls
    {B : Set E} (h : Segments B) : FiniteHulls B 2 := by
  obtain ⟨J,inst,a,b,rfl⟩ := h
  refine finite_hulls (s := fun j => {a j,b j}) (toFinite univ) ?_ (by simp [convexHull_pair])
  intro j _
  refine ⟨by simp,?_⟩
  by_cases h : a j = b j
  · simp [h]
  exact (ncard_pair h).le

theorem SegmentCycle.realize [Finite D] (r s : D → D)
    (ri : Involutive r) (si : Involutive s) (rn : ∀ x, r x ≠ x) (sn : ∀ x, s x ≠ x)
    (a b : D → E) (next : ∀ x, a (s (r x)) = b x)
    (only : ∀ x y, a x = a y → x = y ∨ x = s y) (ne : ∀ x, a x ≠ b x)
    (meet : ∀ i j, i ≠ j → i ≠ r j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i) :
    ∃ (P : Set D) (L : Type) (_ : Fintype L) (γ : L → T → E),
      (∀ x, x ∈ P ∨ r x ∈ P) ∧ (∀ x ∈ P, r x ∉ P) ∧
      (∀ x ∈ P, s x ∉ P) ∧ MapsTo (s ∘ r) P P ∧
      (∀ i, IsEmbedding (γ i)) ∧ (∀ i, Segments (range (γ i))) ∧
      (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ d ∈ P, segment ℝ (a d) (b d)) = ⋃ i, range (γ i) := by
  obtain ⟨L,fin,n,nz,e,inj,dis,cov,rev,step⟩ := cycle_graph r s ri si rn sn
  let : ∀ l, NeZero (n l) := nz
  let P := ⋃ i, range (e i)
  have advance (l i) : a (e l (i+1)) = b (e l i) := by rw [step,next]
  have vertex (l i m j) (h : a (e l i) = a (e m j)) : e l i = e m j := by
    refine (only _ _ h).resolve_right fun eq => rev m j l (i-1) ?_
    apply si.injective
    rw [← step,sub_add_cancel,eq]
  have one (l) : ∃ γ : T → E, IsEmbedding γ ∧
      range γ = ⋃ i, segment ℝ (a (e l i)) (b (e l i)) := by
    simp_rw [← advance]
    refine circle (fun i => a (e l i)) (fun i => by rw [advance]; exact ne _)
      (fun i j h => inj _ (vertex _ _ _ _ h)) ?_
    simp only [advance]
    exact fun i j d => meet _ _ ((inj l).ne d) (rev l i l j)
  choose γ emb im using one
  refine ⟨P,L,fin,γ,?_,?_,?_,?_,emb,fun l => ⟨_,inferInstance,a ∘ e l,b ∘ e l,im l⟩,?_,?_⟩
  · intro x
    obtain ⟨l,i,h|h⟩ := cov x
    · exact .inl (mem_iUnion.mpr ⟨l,i,h⟩)
    exact .inr (mem_iUnion.mpr ⟨l,i,h⟩)
  · intro x hx hy
    obtain ⟨l,i,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨m,j,h⟩ := mem_iUnion.mp hy
    exact rev m j l i h
  · intro x hx hy
    obtain ⟨l,i,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨m,j,h⟩ := mem_iUnion.mp hy
    apply rev m j l (i-1)
    rw [h,← sub_add_cancel i 1,step,si,sub_add_cancel]
  · intro x hx
    obtain ⟨l,i,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨l,i+1,step l i⟩
  · intro l m d
    rw [im,im]
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have diff (u v) : e l u ≠ e m v := fun eq =>
      disjoint_left.mp (dis l m d) ⟨u,eq⟩ (mem_range_self v)
    have endpoint (k r) (h : x = a (e k r) ∨ x = b (e k r)) :
        ∃ t, x = a (e k t) := by
      rw [← advance] at h
      exact h.elim (fun e => ⟨r,e⟩) (fun e => ⟨r+1,e⟩)
    obtain ⟨u,hu⟩ := endpoint _ _ (meet _ _ (diff i j) (rev _ _ _ _) _ hi hj)
    obtain ⟨v,hv⟩ := endpoint _ _ (meet _ _ (diff i j).symm (rev _ _ _ _) _ hj hi)
    exact diff u v (vertex _ _ _ _ (hu.symm.trans hv))
  simp only [im,P,biUnion_iUnion,biUnion_range]

end
end WeakSakuma
end
end

/-! ## ProjectedCircles -/
section

/-!
# Embedded projections from an orientation of the segments

Choose the positive order directly on each segment. This gives another
decomposition of the same double set with the same labels.
Swapping the preimages reverses an oriented segment. It has no fixed
vertex, and distinct disjoint faces cannot form a fixed edge. The same cyclic ordering as for ordinary polygons now chooses
one entire lift of each projected component.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {g : StandardDisk → X}
  (e : StandardDisk ≃ₜ ↥K.points)

theorem double_off (g : StandardDisk → X) : ∀ x ∈ doubleCoords e g, x.1 ≠ x.2 := by
  rintro _ ⟨z,hz,rfl⟩ eq
  exact hz.1 (e.injective (Subtype.ext eq))

theorem projected_circles {u : Orientation V} {v : V → R3} {W : Set V}
    (F : Decomposition K v W (doubleCoords e g)) (inj : u.Coherent K)
    (nonzero : ∀ i, F.sign u i (F.a i) (F.b i) ≠ 0) :
    ∃ (L : Type) (_ : Fintype L) (γ : L → T → (V → ℝ) × (V → ℝ)),
      (∀ i, IsEmbedding (γ i)) ∧ (∀ i, Segments (range (γ i))) ∧
      (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ i, range (γ i)) ⊆ doubleCoords e g ∧
      (∀ x ∈ doubleCoords e g, x ∈ ⋃ i, range (γ i) ∨ x.swap ∈ ⋃ i, range (γ i)) ∧
      (∀ x ∈ ⋃ i, range (γ i), x.swap ∉ ⋃ i, range (γ i)) := by
  let J := Pieces K (doubleCoords e g)
  have orient (i : J) : ∃ x y, facePair K v i.val.1 i.val.2 = segment ℝ x y ∧
      0 < F.sign u i x y := by
    rcases lt_or_gt_of_ne (nonzero i) with h|h
    · exact ⟨F.b i,F.a i,(F.seg i).trans (segment_symm ..),by
        rw [Decomposition.sign,pairSign_neg]; exact neg_pos.mpr h⟩
    exact ⟨F.a i,F.b i,F.seg i,h⟩
  choose a b seg pos using orient
  let D : Decomposition K v W (doubleCoords e g) := ⟨F.data,a,b,seg⟩
  have ia : Injective a := by
    intro i j eq
    by_contra ne
    have lt := (D.adjacent inj i j ne (a i) (b i) (b j) (.inl ⟨rfl,rfl⟩) (.inl ⟨eq,rfl⟩)).2
    exact (mul_pos (pos i) (show 0 < F.sign u j (a i) (b j) by rw [eq]; exact pos j)).not_ge lt.le
  let r := D.other
  have ri : Involutive r := fun _ => Subtype.ext rfl
  have ra (i) : (a i).swap = b (r i) := by
    apply (D.ends_swap i (a i) (.inl rfl)).resolve_left
    intro h
    have k : (b i).swap = b (r i) := (D.ends_swap i (b i) (.inr rfl)).resolve_left
      (fun e => D.ne i (Prod.swap_injective (h.trans e.symm)))
    have lt := neg_neg_of_pos (pos i)
    have rev : F.sign u (r i) (a i).swap (b i).swap = - F.sign u i (a i) (b i) :=
      pairSign_swap u v _ _ _ _ (D.left i).2.2 (D.right i).2.2
    rw [← rev,show (a i).swap = a (r i) from h,k] at lt
    exact (pos (r i)).not_ge lt.le
  have rb (i) : (b i).swap = a (r i) := by rw [← ri i,← ra (r i),ri]; rfl
  have join (i : J) : ∃ j, (a i).swap = a j := by
    obtain ⟨k,ne,ends,_⟩ := D.neighbor i (a i) (.inl rfl)
    have e := ends.resolve_left fun h => ne (ia h.symm)
    exact ⟨r k,(congrArg Prod.swap e).trans (rb k)⟩
  choose s flip using join
  have cover : doubleCoords e g = ⋃ j, segment ℝ (a j) (b j) := D.cover
  have meet := D.meet
  have si : Involutive s := fun i => ia ((flip (s i)).symm.trans (by rw [← flip]; rfl))
  have next (i) : a (s (r i)) = b i := (flip (r i)).symm.trans (congrArg Prod.swap (rb i).symm)
  have off (i) (x) (hx : x ∈ segment ℝ (a i) (b i)) : x.1 ≠ x.2 :=
    double_off e g _ (by rw [cover]; exact mem_iUnion.mpr ⟨i,hx⟩)
  have sn (i) : s i ≠ i := by
    intro h
    exact off i _ (left_mem_segment ..) (congrArg Prod.snd ((flip i).trans (congrArg a h)))
  have rn (i) : r i ≠ i := by
    intro h
    obtain ⟨ok,s,_,_⟩ := D.data.info i
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < i.val.1.card by rw [s]; decide)
    exact Finset.disjoint_left.mp ok.2.2.2.2 hw (show w ∈ (r i).val.1 by rw [h]; exact hw)
  obtain ⟨P,L,fin,γ,pick,avoid,avoid',closed,emb,segments,dis,im⟩ := SegmentCycle.realize r s ri si rn sn
    a b next (fun _ _ h => .inl (ia h)) D.ne (fun i j n _ => meet i j n)
  have swap (i x) (h : x ∈ segment ℝ (a i) (b i)) :
      x.swap ∈ segment ℝ (a (r i)) (b (r i)) := by
    rw [← seg] at h ⊢
    exact flip_pair h
  refine ⟨L,fin,γ,emb,segments,dis,?_⟩
  rw [← im]
  refine ⟨iUnion₂_subset (fun i _ => (subset_iUnion (fun j => segment ℝ (a j) (b j)) i).trans cover.ge),?_,?_⟩
  · intro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp (cover.subset hx)
    rcases pick i with p|p
    · exact .inl (mem_iUnion₂.mpr ⟨i,p,h⟩)
    exact .inr (mem_iUnion₂.mpr ⟨_,p,swap i x h⟩)
  have start {x : Coords V} (hx : x ∈ ⋃ i ∈ P, segment ℝ (a i) (b i))
      (hy : x.swap ∈ ⋃ i ∈ P, segment ℝ (a i) (b i)) :
      ∃ i ∈ P, x = a i := by
    obtain ⟨i,p,hi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,q,hj⟩ := mem_iUnion₂.mp hy
    have diff : i ≠ r j := fun h => avoid j q (h ▸ p)
    exact (meet i (r j) diff x hi (swap j _ hj)).elim
      (fun h => ⟨i,p,h⟩) (fun h => ⟨_,closed p,h.trans (next i).symm⟩)
  intro x hx hy
  obtain ⟨i,p,rfl⟩ := start hx hy
  obtain ⟨j,q,e⟩ := start hy hx
  exact avoid' i p (ia (e.symm.trans (flip i)) ▸ q)

end
end WeakSakuma.Position
end
end

/-! ## SimplexHulls -/
section

/-!
# The convex hulls of a finite barycentric complex

Each realized support contributes a single convex hull of coordinate
vertices. Face closure recovers every point in the hull, including the
ones where a barycentric coordinate is zero.
-/
@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set StarGraph
noncomputable section

theorem hulls {V : Type} [Fintype V] (K : Tower.Complex V) {k : ℕ}
    (dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ k) :
    FiniteHulls K.points k := by
  classical
  let supports := (fun x : V → ℝ => {i | x i ≠ 0}) '' K.points
  refine finite_hulls (C := supports) (s := fun s => vertex '' s) (toFinite _) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨(toFinite _).image vertex,(ncard_image_le (toFinite _)).trans (dim x hx)⟩
  have hull (x : V → ℝ) (hx : x ∈ K.points) :
      ∃ v, convexHull ℝ (vertex '' {i | x i ≠ 0}) = truncated v 0 {i | x i ≠ 0} := by
    obtain ⟨v,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((K.total _ hx).trans_ne one_ne_zero)
    have eq : corner v 0 = vertex := by funext i j; simp [vertex,corner]
    exact ⟨v,by rw [truncated_hull _ _ _ le_rfl zero_lt_one hv,eq]⟩
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨v,e⟩ := hull x hx
    refine mem_iUnion₂.mpr ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [e]
    exact ⟨K.nonneg x hx,K.total x hx,fun _ h => not_not.mp h,K.nonneg x hx v⟩
  intro y hy
  obtain ⟨_,⟨x,hx,rfl⟩,mem⟩ := mem_iUnion₂.mp hy
  obtain ⟨v,e⟩ := hull x hx
  rw [e] at mem
  exact K.face x hx y mem.1 mem.2.1 fun j h => mem.2.2.1 j fun n => n h

end
end WeakSakuma.Tower.Complex
end
end

/-! ## StarSkeleton -/
section

/-!
# The two-skeleton of a finite family of sets

The edges and triangles are indexed by unordered sets of two and three
labels with nonempty common intersection. The incidence relation between
these two lists is inclusion of the underlying sets of labels.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {X V : Type}

abbrev Overlap (U : V → Set X) (n : ℕ) :=
  {s : Finset V // s.card = n ∧ ∃ x, ∀ v ∈ s, x ∈ U v}

namespace Overlap
variable {U : V → Set X} {n m : ℕ} [DecidableEq V]

private theorem edge (E : Fin m ≃ Overlap U 2) {u v : V} (ne : u ≠ v)
    (meet : (U u ∩ U v).Nonempty) : ∃ a, (E a).val = {u,v} := by
  obtain ⟨x,hu,hv⟩ := meet
  let t : Overlap U 2 := ⟨{u,v},Finset.card_pair ne,x,by
    simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro hu hv⟩
  exact ⟨E.symm t,congrArg Subtype.val (E.apply_symm_apply t)⟩

private theorem edges (E : Fin m ≃ Overlap U 2) {u v w : V}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    ∃ a b c, (E a).val = {u,v} ∧ (E b).val = {v,w} ∧ (E c).val = {w,u} := by
  obtain ⟨x,⟨hu,hv⟩,hw⟩ := meet
  obtain ⟨a,ha⟩ := edge E uv ⟨x,hu,hv⟩
  obtain ⟨b,hb⟩ := edge E vw ⟨x,hv,hw⟩
  obtain ⟨c,hc⟩ := edge E uw.symm ⟨x,hw,hu⟩
  exact ⟨a,b,c,ha,hb,hc⟩

private theorem face (T : Fin n ≃ Overlap U 3) {u v w : V}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    ∃ t, (T t).val = {u,v,w} := by
  obtain ⟨x,⟨hu,hv⟩,hw⟩ := meet
  let s : Overlap U 3 := ⟨{u,v,w},Finset.card_eq_three.mpr ⟨u,v,w,uv,uw,vw,rfl⟩,x,by
    simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro hu (And.intro hv hw)⟩
  exact ⟨T.symm s,congrArg Subtype.val (T.apply_symm_apply s)⟩

private theorem sides (E : Fin m ≃ Overlap U 2) {u v w : V} {a b c : Fin m}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ha : (E a).val = {u,v}) (hb : (E b).val = {v,w}) (hc : (E c).val = {w,u}) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ d, d = a ∨ d = b ∨ d = c ↔ (E d).val ⊆ ({u,v,w} : Finset V) := by
  have ab : a ≠ b := by
    rintro rfl
    have h : u ∈ (E a).val := by simp [ha]
    simp [hb,uv,uw] at h
  have ac : a ≠ c := by
    rintro rfl
    have h : v ∈ (E a).val := by simp [ha]
    simp [hc,uv.symm,vw] at h
  have bc : b ≠ c := by
    rintro rfl
    have h : v ∈ (E b).val := by simp [hb]
    simp [hc,uv.symm,vw] at h
  have pair : Finset.powersetCard 2 ({v,w} : Finset V) = {{v,w}} := by
    simpa only [Finset.card_pair vw] using Finset.powersetCard_self ({v,w} : Finset V)
  have all : ({u,v,w} : Finset V).powersetCard 2 = {{u,v},{v,w},{w,u}} := by
    rw [Finset.powersetCard_succ_insert (by simp [uv,uw]) 1,pair,Finset.powersetCard_one]
    simp [Finset.pair_comm u w]
  refine ⟨ab,ac,bc,fun d => ?_⟩
  have h : (E d).val ∈ ({u,v,w} : Finset V).powersetCard 2 ↔ (E d).val ⊆ {u,v,w} :=
    Finset.mem_powersetCard.trans (and_iff_left (E d).property.1)
  rw [← h,all,← ha,← hb,← hc]
  simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.val_inj,E.injective.eq_iff]

private theorem ends {S : Skeleton} (e : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2)
    (el : ∀ a, (E a).val = {e (S.left a),e (S.right a)})
    (a : Fin S.e) (u v : Fin S.v) : S.Ends a u v ↔ (E a).val = {e u,e v} := by
  rw [el,← Finset.coe_inj,Finset.coe_insert,Finset.coe_insert,Finset.coe_singleton,
    Finset.coe_singleton,Set.pair_eq_pair_iff]
  simp only [Skeleton.Ends,e.injective.eq_iff]

end Overlap

structure Numbered {V X : Type} (U : V → Set X) where
  sk : Skeleton
  v : Fin sk.v ≃ V
  E : Fin sk.e ≃ Overlap U 2
  T : Fin sk.f ≃ Overlap U 3
  nerve : sk.Nerve (U ∘ v)
  tri : sk.Triangles
  dis : sk.Distinct
  ends : ∀ a i, i ∈ (E a).val ↔ i = v (sk.left a) ∨ i = v (sk.right a)
  sides : ∀ a t, a ∈ sk.sidesOf t ↔ (E a).val ⊆ (T t).val

/-- Enumerating the unordered overlaps gives the precise two-skeleton
of the nerve, including every incidence of an edge in a triangle. -/
theorem numbered [Fintype V] (U : V → Set X) (ne : ∀ v, (U v).Nonempty) :
    Nonempty (Numbered U) := by
  classical
  let e := (Fintype.equivFin V).symm
  let E := (Finite.equivFin (Overlap U 2)).symm
  let T := (Finite.equivFin (Overlap U 3)).symm
  have ends (a) : ∃ u v : Fin (Fintype.card V), (E a).val = {e u,e v} := by
    obtain ⟨u,v,_,eq⟩ := Finset.card_eq_two.mp (E a).property.1
    exact ⟨e.symm u,e.symm v,by simp [eq]⟩
  choose left right el using ends
  -- Choose the vertices of each triangular overlap first, then read
  -- the three edges in this same order for all the incidence laws.
  choose u v w uv uw vw labels using fun t => Finset.card_eq_three.mp (T t).property.1
  have meet (t) : (U (u t) ∩ U (v t) ∩ U (w t)).Nonempty := by
    obtain ⟨x,hx⟩ := (T t).property.2
    rw [labels t] at hx
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at hx
    exact ⟨x,⟨hx.1,hx.2.1⟩,hx.2.2⟩
  choose i j k ei ej ek using fun t => Overlap.edges E (uv t) (uw t) (vw t) (meet t)
  let S : Skeleton := ⟨_,_,_,left,right,i,j,k⟩
  have raw (t) : i t ≠ j t ∧ i t ≠ k t ∧ j t ≠ k t ∧
      ∀ a, a = i t ∨ a = j t ∨ a = k t ↔ (E a).val ⊆ (T t).val := by
    rw [labels t]
    exact Overlap.sides E (uv t) (uw t) (vw t) (ei t) (ej t) (ek t)
  have dis : S.Distinct := fun t => ⟨(raw t).1,(raw t).2.1,(raw t).2.2.1⟩
  have el (a) : (E a).val = {e (S.left a),e (S.right a)} := el a
  have end_iff := Overlap.ends (S := S) e E el
  refine ⟨⟨S,e,E,T,?_,?_,dis,fun a z => by simp [el],fun a t => ?_⟩⟩
  · constructor
    · intro a eq
      have c := (E a).property.1
      simp [el,eq] at c
    · intro a b u v ha hb
      exact E.injective (Subtype.ext (((end_iff a u v).mp ha).trans ((end_iff b u v).mp hb).symm))
    · intro u v
      change (U (e u) ∩ U (e v)).Nonempty ↔ _
      constructor
      · intro meet
        by_cases h : u = v
        · exact Or.inl h
        obtain ⟨a,ha⟩ := Overlap.edge E (e.injective.ne h) meet
        exact Or.inr ⟨a,(end_iff a u v).mpr ha⟩
      rintro (rfl|⟨a,ha⟩)
      · simpa using ne (e u)
      obtain ⟨x,hx⟩ := (E a).property.2
      rw [(end_iff a u v).mp ha] at hx
      exact ⟨x,hx _ (by simp),hx _ (by simp)⟩
    intro u v w uv vw uw meet
    have p := e.injective.ne uv
    have q := e.injective.ne uw
    have r := e.injective.ne vw
    obtain ⟨a,b,c,ha,hb,hc⟩ := Overlap.edges E p q r meet
    obtain ⟨t,ht⟩ := Overlap.face T p q r meet
    obtain ⟨ab,ac,bc,sub⟩ := Overlap.sides E p q r ha hb hc
    refine ⟨a,b,c,t,(end_iff _ _ _).mpr ha,(end_iff _ _ _).mpr hb,
      ((end_iff _ _ _).mpr hc).symm,?_⟩
    obtain ⟨ij,ik,jk⟩ := dis t
    apply (List.perm_ext_iff_of_nodup (by simp [ab,ac,bc]) (by simp [ij,ik,jk])).mpr
    intro d
    have sub' := (raw t).2.2.2 d
    rw [ht] at sub'
    simpa using (sub d).trans sub'.symm
  · intro t
    refine ⟨e.symm (u t),e.symm (v t),e.symm (w t),?_,?_,?_⟩ <;>
      rw [end_iff,e.apply_symm_apply,e.apply_symm_apply]
    · exact ei t
    · exact ej t
    exact ek t
  simpa only [Skeleton.sidesOf,Finset.mem_insert,Finset.mem_singleton] using (raw t).2.2.2 a

end
end WeakSakuma.Terminal
end
end

/-! ## EdgeCycle -/
section

/-!
# Explicit mod-two fillings of edge cycles

The support of a dual functional records its nonzero coordinates.
Testing on a single edge recovers the parity of the incidence count.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Module
noncomputable section

/-- Over the two-element field a chain is the sum of the coordinate
functionals on its support. -/
theorem dual_support {I : Type} [Fintype I] [DecidableEq I] (φ : Dual Bit (Bits I)) :
    ∃ B : Finset I, φ = ∑ t ∈ B, readBit t := by
  let B := Finset.univ.filter (fun t => φ (atom t) ≠ 0)
  refine ⟨B,?_⟩
  apply (Pi.basisFun Bit I).ext
  intro t
  rw [LinearMap.sum_apply]
  change φ (atom t) = ∑ j ∈ B, atom t j
  have ev : (∑ j ∈ B, atom t j) = if t ∈ B then 1 else 0 := by
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  rw [ev]
  have one : ∀ z : Bit, z ≠ 0 → z = 1 := by decide
  by_cases h : φ (atom t) = 0
  · simp [B,h]
  simp [B,one _ h]

variable (S : Skeleton)

/-- The edge lies on the boundary precisely when it occurs in an odd
number of the chosen triangles. -/
theorem fill_parity (distinct : S.Distinct) {A : Finset (Fin S.e)} {B : Finset (Fin S.f)}
    (fill : ∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) (i : Fin S.e) :
    Odd (B.filter (fun t => i ∈ S.sidesOf t)).card ↔ i ∈ A := by
  have h := fill (atom i)
  have eval : (∑ j ∈ A, atom i j) = if i ∈ A then 1 else 0 := by
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  simp only [eval,side_bit distinct,Finset.sum_boole] at h
  rw [Nat.odd_iff,← ZMod.val_natCast,h]
  split <;> simp_all only [ZMod.val_one,ZMod.val_zero,zero_ne_one]

end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## FaceBoundary -/
section

/-!
# Face boundaries have even degree

The boundary of a selection of triangles consists of exactly the edges
incident to an odd number of selected triangles. Its degree at a vertex
is even because the composite coboundary vanishes on the vertex atom.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton)

/-- Select the boundary edges by counting the incident faces modulo two. -/
def faceBoundary (B : Finset (Fin S.f)) : Finset (Fin S.e) :=
  Finset.univ.filter fun i => Odd (B.filter fun t => i ∈ S.sidesOf t).card

theorem boundary_sum (distinct : S.Distinct) (B : Finset (Fin S.f)) (x : Vec S.e) :
    (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ S.faceBoundary B, x i := by
  obtain ⟨A,eq⟩ := dual_support (S.d₁.dualMap (∑ t ∈ B, readBit t))
  have fill (y : Vec S.e) : (∑ t ∈ B, S.d₁ y t) = ∑ i ∈ A, y i := by
    have h := DFunLike.congr_fun eq y
    rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply] at h
    exact h
  have edges : S.faceBoundary B = A := by
    ext i
    simp only [faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    exact S.fill_parity distinct fill i
  rw [edges,fill]

/-- A mod-two edge sum vanishes on coboundaries exactly when all degrees are even. -/
theorem cycle_iff (ends : ∀ i, S.left i ≠ S.right i) (C : Finset (Fin S.e)) :
    (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) ↔
      ∀ v, Even (C.filter fun i => S.left i = v ∨ S.right i = v).card := by
  let g := S.d₀.dualMap (∑ i ∈ C, readBit i)
  have eval (z) : g z = ∑ i ∈ C, S.d₀ z i := by
    unfold g
    rw [LinearMap.dualMap_apply,LinearMap.sum_apply]
    rfl
  have test : (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) ↔ ∀ v, g (atom v) = 0 := by
    refine ⟨fun p v => (eval _).trans (p _),fun h z => ?_⟩
    have e : g = 0 := (Pi.basisFun Bit (Fin S.v)).ext h
    rw [← eval,e]
    rfl
  rw [test]
  refine forall_congr' fun v => ?_
  have inc (i : Fin S.e) : S.d₀ (atom v) i =
      if S.left i = v ∨ S.right i = v then 1 else 0 := by
    change atom v (S.left i) + atom v (S.right i) = _
    by_cases h : S.left i = v
    · have ne : S.right i ≠ v := fun e => ends i (h.trans e.symm)
      simp [atom,Pi.basisFun_apply,h,ne]
    simp [atom,Pi.basisFun_apply,Pi.single_apply,h]
  rw [eval,Nat.even_iff,← ZMod.val_natCast]
  simp only [inc,Finset.sum_boole]
  exact (ZMod.val_eq_zero _).symm

/-- The boundary edges have even degree at every vertex. -/
theorem boundary_even (tri : S.Triangles) (distinct : S.Distinct)
    (dis : ∀ i, S.left i ≠ S.right i) (B : Finset (Fin S.f)) :
    ∃ A : Finset (Fin S.e), (∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) ∧
      ∀ v, Even (A.filter (fun i => S.left i = v ∨ S.right i = v)).card := by
  refine ⟨S.faceBoundary B,S.boundary_sum distinct B,(S.cycle_iff dis _).mp ?_⟩
  intro z
  have zero := LinearMap.mem_ker.mp (S.complex tri ⟨z,rfl⟩)
  simp only [← S.boundary_sum distinct,zero,Pi.zero_apply,Finset.sum_const_zero]

end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## Piece -/
section
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
open scoped Classical
noncomputable section
variable (S : Skeleton) (A : Finset (Fin S.f))

def usedEdges := A.biUnion S.sidesOf
def usedVertices := (S.usedEdges A).biUnion fun e => {S.left e, S.right e}
/-- Cochains closed on the specified faces come from vertex labels on the given edges. -/
def ExactOn (E : Finset (Fin S.e)) : Prop :=
  ∀ x : Vec S.e, (∀ t ∈ A, S.d₁ x t = 0) → ∃ z, ∀ i ∈ E, S.d₀ z i = x i
def dualConnected : Prop := A.Nonempty ∧ ∀ C : Finset (Fin S.f), C.Nonempty → C ⊂ A →
    ∃ i t, t ∈ C ∧ ∃ u ∈ A \ C, i ∈ S.sidesOf t ∧ i ∈ S.sidesOf u
def thin : Prop := ∀ i : Fin S.e, (A.filter fun t => i ∈ S.sidesOf t).card ≤ 2
def free : Prop := ∃ i : Fin S.e, (A.filter fun t => i ∈ S.sidesOf t).card = 1
end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## PieceFill -/
section

/-!
# Gluing cochains on two sets of triangles

A closed edge assignment on one part extends if its sum is zero around
each cycle in the common edges. Find vertex labels on those common edges
and use their differences throughout the other part.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
noncomputable section
variable (S : Skeleton) {L R : Finset (Fin S.f)}

theorem shared_once (dis : Disjoint L R)
    (thin : S.thin (L ∪ R)) {i} (hi : i ∈ S.usedEdges L ∩ S.usedEdges R) :
    (L.filter fun t => i ∈ S.sidesOf t).card = 1 ∧
    (R.filter fun t => i ∈ S.sidesOf t).card = 1 := by
  obtain ⟨l,r⟩ := Finset.mem_inter.mp hi
  obtain ⟨a,ha,al⟩ := Finset.mem_biUnion.mp l
  obtain ⟨b,hb,br⟩ := Finset.mem_biUnion.mp r
  have left : 0 < (L.filter fun t => i ∈ S.sidesOf t).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,al⟩⟩
  have right : 0 < (R.filter fun t => i ∈ S.sidesOf t).card :=
    Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,br⟩⟩
  have bound := thin i
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) dis)] at bound
  omega

/-- Test solvability on a given set of edges against cycles on those same edges. -/
private theorem potential (E : Finset (Fin S.e)) (x : Vec S.e)
    (vanish : ∀ C ⊆ E, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) → ∑ i ∈ C, x i = 0) :
    ∃ z, ∀ i ∈ E, S.d₀ z i = x i := by
  let d : Vec S.v →ₗ[Bit] Bits E := LinearMap.pi fun i => (readBit i.val).comp S.d₀
  suffices (fun i : ↥E => x i.val) ∈ LinearMap.range d by
    obtain ⟨z,h⟩ := this
    exact ⟨z,fun i hi => congrFun h ⟨i,hi⟩⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  obtain ⟨C,rfl⟩ := dual_support φ
  let e := Embedding.subtype (fun i => i ∈ E)
  have sub : C.map e ⊆ E := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    exact a.property
  have h := vanish _ sub
  simp only [Finset.sum_map] at h
  rw [LinearMap.sum_apply]
  apply h
  intro z
  rw [Submodule.mem_dualAnnihilator] at hφ
  have hz := hφ _ (LinearMap.mem_range_self d z)
  rw [LinearMap.sum_apply] at hz
  exact hz

theorem glue_labels (dis : S.Distinct)
    (u : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R))) {x y : Vec S.e}
    (a : ∀ t ∈ L, S.d₁ x t = 0) (b : ∀ t ∈ R, S.d₁ y t = 0)
    (agree : ∀ i ∈ S.usedEdges L ∩ S.usedEdges R, x i = y i) :
    ∃ z, (∀ i ∈ S.usedEdges L, S.d₀ z i = x i) ∧ ∀ i ∈ S.usedEdges R, S.d₀ z i = y i := by
  let w (i) := if i ∈ S.usedEdges L then x i else y i
  have l (i) (hi : i ∈ S.usedEdges L) : w i = x i := ite_eq_left hi
  have r (i) (hi : i ∈ S.usedEdges R) : w i = y i := by
    unfold w
    split
    · exact agree i (Finset.mem_inter.mpr ⟨by assumption,hi⟩)
    rfl
  have closed (D : Finset (Fin S.f)) (f : Vec S.e) (h : ∀ i ∈ S.usedEdges D, w i = f i)
      (p : ∀ t ∈ D, S.d₁ f t = 0) (t) (ht : t ∈ D) : S.d₁ w t = 0 := by
    rw [← p t ht,S.by_sides dis,S.by_sides dis]
    exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩)
  obtain ⟨z,h⟩ := u w (fun t ht =>
    (Finset.mem_union.mp ht).elim (closed _ _ l a t) (closed _ _ r b t))
  rw [usedEdges,Finset.union_biUnion] at h
  exact ⟨z,fun i m => (h i (Finset.mem_union_left _ m)).trans (l i m),
    fun i m => (h i (Finset.mem_union_right _ m)).trans (r i m)⟩

theorem exact_left (tri : S.Triangles) (dis : S.Distinct)
    (u : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R)))
    (vanish : ∀ C ⊆ S.usedEdges L ∩ S.usedEdges R, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) →
      ∀ x, (∀ t ∈ L, S.d₁ x t = 0) → ∑ i ∈ C, x i = 0) :
    S.ExactOn L (S.usedEdges L) := by
  intro x hx
  obtain ⟨z,hz⟩ := S.potential _ x (fun C sub cyc => vanish C sub cyc x hx)
  have zero : S.d₁ (S.d₀ z) = 0 := LinearMap.mem_ker.mp (S.complex tri ⟨z,rfl⟩)
  obtain ⟨y,hy,_⟩ := S.glue_labels dis u hx (fun t _ => congrFun zero t)
    (fun i hi => (hz i hi).symm)
  exact ⟨y,hy⟩

end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## SimpleCap -/
section

/-!
# A simple cycle in an exact complex of edge multiplicity at most two

A minimal filling is connected across edges, and the cycle itself
provides a free edge. The only possible interface cycle is that same boundary, so exactness
restricts to the selected triangles.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
noncomputable section

variable (S : Skeleton)

/-- Closed cochains on the allowed triangles vanish on the desired
cycle. The dual range criterion gives a filling by those triangles. -/
theorem fill_by {L : Finset (Fin S.f)} {P : Finset (Fin S.e)}
    (ex : S.ExactOn L (S.usedEdges L ∪ P))
    (cycle : ∀ z : Vec S.v, ∑ i ∈ P, S.d₀ z i = 0) :
    ∃ A ⊆ L, ∀ x : Vec S.e, (∑ t ∈ A, S.d₁ x t) = ∑ i ∈ P, x i := by
  let d : Vec S.e →ₗ[Bit] Bits L := LinearMap.pi fun t => (readBit t.val).comp S.d₁
  have bound : (∑ i ∈ P, readBit i) ∈ LinearMap.range d.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨z,hz⟩ := ex x (fun t ht => congrFun (LinearMap.mem_ker.mp hx) ⟨t,ht⟩)
    rw [LinearMap.sum_apply,← cycle z]
    exact Finset.sum_congr rfl fun i hi => (hz i (Finset.mem_union_right _ hi)).symm
  obtain ⟨φ,hφ⟩ := bound
  obtain ⟨A,rfl⟩ := dual_support φ
  refine ⟨A.map (Embedding.subtype _),?_,fun x => ?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    exact a.property
  have eq := DFunLike.congr_fun hφ x
  rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply] at eq
  rw [Finset.sum_map]
  exact eq

/-- Only the triangles in L are available. This covers both an entire
triangulated disk and the boundary of a triangulated three-manifold. -/
theorem simple_cap (tri : S.Triangles) (dis : S.Distinct) (ends : ∀ i, S.left i ≠ S.right i)
    {L : Finset (Fin S.f)} (thin : S.thin L) (P : Finset (Fin S.e)) (ne : P.Nonempty)
    (deg : ∀ v, (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
      (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 2)
    (simple : ∀ C ⊆ P, (∀ v, Even (C.filter fun i => S.left i = v ∨ S.right i = v).card) →
      C = ∅ ∨ C = P)
    (ex : S.ExactOn L (S.usedEdges L ∪ P)) :
    ∃ A ⊆ L, S.faceBoundary A = P ∧ S.dualConnected A ∧ S.free A ∧ S.thin A ∧ S.ExactOn A (S.usedEdges A) := by
  have cycle := (S.cycle_iff ends P).mpr fun v => by
    rcases deg v with h|h <;> rw [h] <;> decide
  obtain ⟨A,⟨sub,fill⟩,least⟩ := wellFounded_lt.has_min
    {A | A ⊆ L ∧ ∀ x : Vec S.e, (∑ t ∈ A, S.d₁ x t) = ∑ i ∈ P, x i}
    (S.fill_by ex cycle)
  have parity := S.fill_parity dis fill
  have narrow : S.thin A := fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (thin i)
  obtain ⟨i,hi⟩ := ne
  have odd := (parity i).mpr hi
  have free : S.free A := by
    refine ⟨i,?_⟩
    have h := Nat.odd_iff.mp odd
    have k := narrow i
    omega
  have con : S.dualConnected A := by
    refine ⟨(Finset.card_pos.mp odd.pos).mono (Finset.filter_subset _ _),?_⟩
    intro C pos lt
    obtain ⟨Q,eq,ev⟩ := S.boundary_even tri dis ends C
    by_contra no
    have outside : Q ⊆ P := by
      intro j hj
      obtain ⟨t,ht⟩ := Finset.card_pos.mp ((S.fill_parity dis eq j).mpr hj).pos
      obtain ⟨tc,ti⟩ := Finset.mem_filter.mp ht
      have same : (A.filter fun t => j ∈ S.sidesOf t) = C.filter fun t => j ∈ S.sidesOf t := by
        refine Finset.Subset.antisymm ?_ (Finset.filter_subset_filter _ lt.1)
        intro u hu
        obtain ⟨ua,ui⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Classical.byContradiction (fun h =>
          no ⟨j,t,tc,u,Finset.mem_sdiff.mpr ⟨ua,h⟩,ti,ui⟩),ui⟩
      rw [← parity,same]
      exact (S.fill_parity dis eq j).mpr hj
    rcases simple Q outside ev with zero|all
    · apply least (A \ C) ⟨Finset.sdiff_subset.trans sub,?_⟩ (Finset.sdiff_ssubset lt.1 pos)
      intro x
      rw [← fill x,← Finset.sum_sdiff lt.1,eq x,zero,Finset.sum_empty,add_zero]
    exact least C ⟨lt.1.trans sub,fun x => (eq x).trans (by rw [all])⟩ lt
  refine ⟨A,sub,?_,con,free,narrow,?_⟩
  · ext j
    simp only [faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,parity]
  apply S.exact_left (R := L \ A) tri dis
  · rw [Finset.union_sdiff_of_subset sub]
    intro x hx
    obtain ⟨z,hz⟩ := ex x hx
    exact ⟨z,fun i hi => hz i (Finset.mem_union_left _ hi)⟩
  intro C shared cycle x hx
  have inP : C ⊆ P := by
    have th : S.thin (A ∪ (L \ A)) := by rw [Finset.union_sdiff_of_subset sub]; exact thin
    intro j hj
    apply (parity j).mp
    rw [(S.shared_once Finset.disjoint_sdiff th (shared hj)).1]
    exact odd_one
  rcases simple C inP ((S.cycle_iff ends _).mp cycle) with h|h
  · rw [h,Finset.sum_empty]
  rw [h,← fill]
  exact Finset.sum_eq_zero hx

end
end WeakSakuma.Terminal.Skeleton
end
end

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

/-! ## ThinBand -/
section

/-!
# Capping a thinner subannulus

Choose the direction in which all levels below the center miss the disk.
Compress the annulus into its middle half. A second reparametrization of
the original annulus moves the disk rim from the center to the new upper
edge. The new band pulls back into the exterior half and its center rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

namespace ThinBand

open unitInterval

/-- The increasing map 1 − (1 − t)² fixes both ends and sends 1/2 to 3/4. -/
def stretch (t : I) : I := σ (σ t * σ t)

theorem stretch_mono : StrictMono stretch := by
  intro a b h
  apply strictAnti_symm
  exact mul_self_lt_mul_self (σ b).property.1
    (show (σ b).val < (σ a).val from strictAnti_symm h)

theorem stretch_cont : Continuous stretch :=
  continuous_symm.comp (continuous_symm.mul continuous_symm)

abbrev mid := squeeze halfLevel

theorem half_pos : (0:I) < halfLevel := by change (0:ℝ) < 1/2; norm_num

theorem mid_emb : IsEmbedding mid := squeeze_emb half_pos

theorem mid_center : mid halfLevel = halfLevel := squeeze_center _

theorem stretch_top : stretch halfLevel = mid 1 := by
  apply Subtype.ext
  norm_num [mid,squeeze,stretch,halfLevel,coe_symm_eq]

theorem from_lower (t : I) : ∃ a : I, a ≤ halfLevel ∧ stretch a = mid t := by
  obtain ⟨a,i,e⟩ := intermediate_value_Icc half_pos.le stretch_cont.continuousOn
    (show mid t ∈ Icc (stretch 0) (stretch halfLevel) from
      ⟨by simp [stretch],stretch_top.symm ▸ (squeeze_strict half_pos).monotone
        (show t ≤ (1:I) from le_top)⟩)
  exact ⟨a,i.2,e⟩

variable {γ : T → StandardDisk} {b : T × I → StandardDisk}
    {d : StandardDisk → StandardDisk}

theorem directed (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (ed : IsEmbedding d) (bd : ∀ s, d (diskBoundary s) = γ s)
    (off : ∀ s t, t < halfLevel → b (s,t) ∉ range d) :
    ∃ B : OneBand γ, ∀ s t, B.band (s,t) = b (s,mid t) := by
  have front (p : T × I) (m : b p ∉ interior (range b)) : Prod.map id stretch p = p := by
    refine Prod.ext rfl (show stretch p.2 = p.2 from ?_)
    by_cases z : p.2 = 0
    · simp [z,stretch]
    by_cases o : p.2 = 1
    · simp [o,stretch]
    exact (m (interior_maximal (image_subset_range b _) (band_open eb)
      ⟨p,⟨unitInterval.pos_iff_ne_zero.mpr z,unitInterval.lt_one_iff_ne_one.mpr o⟩,rfl⟩)).elim
  obtain ⟨G,eG,onBand,_⟩ := BoundaryPush.extend_box eb (continuous_id.prodMap stretch_cont)
    (Injective.prodMap injective_id stretch_mono.injective) front
  have move (s t) : G (b (s,t)) = b (s,stretch t) := onBand (s,t)
  let A : T × I → StandardDisk := b ∘ Prod.map id mid
  have eA : IsEmbedding A := eb.comp (IsEmbedding.id.prodMap mid_emb)
  have cA : range (fun s => A (s,halfLevel)) = range γ := by
    change range (fun s => b (s,mid halfLevel)) = _
    rw [mid_center,center]
  have seam : range (fun s => A (s,1)) = range ((G ∘ d) ∘ diskBoundary) := by
    have eq : (fun s => A (s,1)) = G ∘ (fun s => b (s,halfLevel)) := by
      funext s
      change b (s,mid 1) = G (b (s,halfLevel))
      rw [move,stretch_top]
    rw [eq,range_comp,center,comp_assoc,range_comp,show d ∘ diskBoundary = γ from funext bd]
  have clean (z : StandardDisk) (hz : ‖z.val‖ < 1) : (G ∘ d) z ∉ range A := by
    rintro ⟨⟨s,t⟩,he⟩
    obtain ⟨a,le,ha⟩ := from_lower t
    have eq : b (s,a) = d z := by
      apply eG.injective
      rw [move,ha]
      exact he
    rcases le.eq_or_lt with rfl|lt
    · have h : d z ∈ range γ := center ▸ (show d z ∈ range (fun s => b (s,halfLevel)) from ⟨s,eq⟩)
      obtain ⟨u,hu⟩ := h
      exact no_edge hz u (ed.injective ((bd u).trans hu))
    exact off s a lt ⟨z,eq.symm⟩
  have outer (s : T) : diskBoundary s ∉ range (fun t => A (t,0)) := by
    rintro ⟨u,h⟩
    have pos : 0 < mid 0 := by
      rw [← Subtype.coe_lt_coe]
      norm_num [mid,squeeze,halfLevel]
    exact band_inside eb u pos (squeeze_strict half_pos zero_lt_one |>.trans_le le_top) s h
  exact ⟨OneBand.attach A eA cA (G ∘ d) (eG.isEmbedding.comp ed) seam clean outer,fun _ _ => rfl⟩

end ThinBand

end
end WeakSakuma
end
end

/-! ## PatchAvoid -/
section

/-!
# Excluding other parts of the source from a crossing chart

The open parts of the two source bands contain both preimages of each
central point. The image of their compact complement can therefore be
removed from the target without losing any point of the middle curve.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology

theorem CappedPair.clear_axes {X : Type} [TopologicalSpace X] [T2Space X]
    {f : StandardDisk → X} {γ η : T → StandardDisk} {U : Set X}
    (P : CappedPair f U γ η) (c : Continuous f) (two : AtMostTwo f)
    {J : T × I × I → X} (ej : IsEmbedding J)
    {A B : T × I → StandardDisk} (ea : IsEmbedding A) (eb : IsEmbedding B)
    (ca : ∀ s, A (s,halfLevel) = γ s) (cb : ∀ s, B (s,halfLevel) = η s)
    (hor : ∀ s u, J (s,u,halfLevel) = f (A (s,u)))
    (vert : ∀ s v, J (s,halfLevel,v) = f (B (s,v))) :
    ∃ V : Set X, IsOpen V ∧ range (f ∘ γ) ⊆ V ∧
      ∀ s u v, J (s,u,v) ∈ V → J (s,u,v) ∈ range f → u = halfLevel ∨ v = halfLevel := by
  let D := {p : T × I | 0 < p.2 ∧ p.2 < 1}
  let Z := A '' D ∪ B '' D
  have op : IsOpen Z := (band_open ea).union (band_open eb)
  have closed : IsClosed (f '' Zᶜ) := (op.isClosed_compl.isCompact.image c).isClosed
  refine ⟨(f '' Zᶜ)ᶜ,closed.isOpen_compl,?_,?_⟩
  · rintro _ ⟨s,rfl⟩ ⟨z,hz,eq⟩
    have mid : (s,halfLevel) ∈ D := by
      change (0 : ℝ) < 1/2 ∧ (1 : ℝ)/2 < 1
      norm_num
    have ne : γ s ≠ η s := fun e => disjoint_left.mp P.dis (mem_range_self s) ⟨s,e.symm⟩
    apply hz
    by_cases a : γ s = z
    · exact Or.inl ⟨_,mid,(ca s).trans a⟩
    have b := two _ _ _ ne a (P.agree s).symm eq.symm
    exact Or.inr ⟨_,mid,(cb s).trans b⟩
  · rintro s u v h ⟨z,eq⟩
    have hz : z ∈ Z := by_contra fun bad => h ⟨z,bad,eq⟩
    rcases hz with ⟨⟨t,w⟩,_,rfl⟩ | ⟨⟨t,w⟩,_,rfl⟩
    · exact Or.inr (congrArg (fun x => x.2.2) (ej.injective (eq.symm.trans (hor t w).symm)))
    exact Or.inl (congrArg (fun x => x.2.1) (ej.injective (eq.symm.trans (vert t w).symm)))

end WeakSakuma
end
end

/-! ## FlatLocal -/
section


/-!
# Affine transverse coordinates through the local construction

The annular reparametrization used for the cap may be nonlinear.
The restriction used for each annulus itself is affine, with either
orientation. This preserves the plane covers of both joining strips.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
    {γ η : T → StandardDisk} {U : Set X}

/-- On each axis a single marked point determines the lift. The lifted
axis is embedded, so the strip parametrizing it is embedded as well. -/
private theorem lift_axis (loc : IsLocallyInjective q) (cf : Continuous f)
    {b : T × I → StandardDisk} (cb : Continuous b)
    {a : T × I → X} (ea : IsEmbedding a)
    (agree : a (0,halfLevel) = f (b (0,halfLevel)))
    (proj : ∀ s t, q (a (s,t)) = q (f (b (s,t)))) :
    IsEmbedding b ∧ ∀ s t, a (s,t) = f (b (s,t)) := by
  have e : a = f ∘ b := (T2Space.isSeparatedMap q).eq_of_comp_eq loc
    ea.continuous (cf.comp cb) (funext fun z => proj z.1 z.2) _ agree
  have inj : Injective b := fun x y h => ea.injective (by rw [e,comp_apply,comp_apply,h])
  exact ⟨(cb.isClosedEmbedding inj).isEmbedding,fun s t => congrFun e (s,t)⟩

open ThinBand in
private theorem thin_affine {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s) :
    ∃ (B : OneBand γ) (r : I → I), IsEmbedding r ∧ r halfLevel = halfLevel ∧
      AffineLevel r ∧ (∀ s t, B.band (s,t) = b (s,r t)) := by
  obtain ⟨d,ed,bd⟩ := cap
  have seam : range (fun s => b (s,halfLevel)) = range (d ∘ diskBoundary) := by
    rw [show d ∘ diskBoundary = γ from funext bd,center]
  rcases band_side eb ed.isEmbedding seam with left|right
  · obtain ⟨B,h⟩ := ThinBand.directed eb center ed.isEmbedding bd left
    exact ⟨B,mid,mid_emb,mid_center,squeeze_affine _,h⟩
  let a : T × I → StandardDisk := b ∘ Prod.map id unitInterval.symm
  have flip : IsEmbedding unitInterval.symm := unitInterval.symmHomeomorph.isEmbedding
  have ea : IsEmbedding a := eb.comp (IsEmbedding.id.prodMap flip)
  have fix : unitInterval.symm halfLevel = halfLevel := by
    ext
    norm_num [unitInterval.coe_symm_eq,halfLevel]
  have ca : range (fun s => a (s,halfLevel)) = range γ := by
    change range (fun s => b (s,unitInterval.symm halfLevel)) = _
    rw [fix,center]
  have off (s : T) (t : I) (h : t < halfLevel) : a (s,t) ∉ range d := by
    have lt := unitInterval.strictAnti_symm h
    rw [fix] at lt
    exact right _ _ lt
  obtain ⟨B,h⟩ := ThinBand.directed ea ca ed.isEmbedding bd off
  refine ⟨B,unitInterval.symm ∘ mid,flip.comp mid_emb,?_,?_,h⟩
  · rw [comp_apply,mid_center,fix]
  have a : AffineLevel unitInterval.symm :=
    ⟨1,-1,fun t => by simp [unitInterval.coe_symm_eq,sub_eq_add_neg]⟩
  exact a.comp (squeeze_affine _)

private theorem thin_axis {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s)
    {r : I → I} (er : IsEmbedding r) (fix : r halfLevel = halfLevel) :
    ∃ (B : OneBand γ) (p : I → I), IsEmbedding p ∧ AffineLevel p ∧ p halfLevel = halfLevel ∧
      ∀ s t, B.band (s,t) = b (s,r (p t)) := by
  have e : IsEmbedding (b ∘ Prod.map id r) := eb.comp (IsEmbedding.id.prodMap er)
  have c : range (fun s => (b ∘ Prod.map id r) (s,halfLevel)) = range γ := by
    change range (fun s => b (s,r halfLevel)) = _
    rw [fix,center]
  obtain ⟨B,p,ep,hp,ap,eq⟩ := thin_affine e c cap
  exact ⟨B,p,ep,ap,hp,eq⟩

theorem ProjectedGerm.flat_local (G : ProjectedGerm q f γ η) (flat : FlatAxes G.k)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) (loc : IsLocallyInjective q)
    (cf : Continuous f) (two : AtMostTwo f) (pair : CappedPair f U γ η)
    (W : Set X) (ow : IsOpen W) (sw : range (f ∘ γ) ⊆ W) :
    ∃ g : LocalCrossing f U γ η, range g.chart ⊆ W ∧
      ∀ b : Bool, FlatCover (range (fun p : T × I =>
        q (g.box b (p.1,Crossing.lo p.2,Crossing.hi p.2)))) 2 := by
  obtain ⟨w,J,ew,aw,wh,ej,mid,proj⟩ := G.affine_lift home op pair.projected pair.inside
  let A := G.A ∘ Prod.map (id : T → T) w
  let B := G.B ∘ Prod.map (id : T → T) w
  have ca (s) : A (s,halfLevel) = γ s := by
    change G.A (s,w halfLevel) = _
    rw [wh,G.start]
  have cb (s) : B (s,halfLevel) = η s := by
    change G.B (s,w halfLevel) = _
    rw [wh,G.other]
  have cw := continuous_id (X:=T) |>.prodMap ew.continuous
  obtain ⟨ea,hor⟩ := lift_axis loc cf (b:=A) (G.ca.comp cw)
    (ej.comp (IsEmbedding.id.prodMap (isEmbedding_prodMkLeft halfLevel)))
    ((mid 0).trans (congrArg f (ca 0).symm))
    (fun s u => by change q (J (s,u,halfLevel)) = _; rw [proj,wh,G.hor]; rfl)
  obtain ⟨eb,vert⟩ := lift_axis loc cf (b:=B) (G.cb.comp cw)
    (ej.comp (IsEmbedding.id.prodMap (isEmbedding_prodMkRight halfLevel)))
    ((mid 0).trans ((pair.agree 0).symm.trans (congrArg f (cb 0).symm)))
    (fun s v => by change q (J (s,halfLevel,v)) = _; rw [proj,wh,G.vert]; rfl)
  obtain ⟨V,ov,sv,axes⟩ := pair.clear_axes cf two ej ea eb ca cb hor vert
  have center (s) : (s,halfLevel,halfLevel) ∈ J ⁻¹' (V ∩ U ∩ W) := by
    have m : J (s,halfLevel,halfLevel) ∈ range (f ∘ γ) := ⟨s,(mid s).symm⟩
    exact ⟨⟨sv m,pair.inside m⟩,sw m⟩
  obtain ⟨r,er,ar,fix,small⟩ := shrink_affine (((ov.inter op).inter ow).preimage ej.continuous) center
  obtain ⟨L,p,ep,ap,hp,l⟩ := thin_axis ea (congrArg range (funext ca)) pair.cap er fix
  obtain ⟨R,d,ed,ad,hd,k⟩ := thin_axis eb (congrArg range (funext cb)) pair.other er fix
  let j := J ∘ Prod.map id (Prod.map (r ∘ p) (r ∘ d))
  have emb : IsEmbedding j := ej.comp (IsEmbedding.id.prodMap ((er.comp ep).prodMap (er.comp ed)))
  have h (s u) : j (s,u,halfLevel) = f (L.band (s,u)) := by
    change J (s,r (p u),r (d halfLevel)) = _
    rw [hd,fix,l]
    exact hor s _
  have v (s t) : j (s,halfLevel,t) = f (R.band (s,t)) := by
    change J (s,r (p halfLevel),r (d t)) = _
    rw [hp,fix,k]
    exact vert s _
  have sub (s u v) : j (s,u,v) ∈ V ∩ U ∩ W := small s (p u) (d v)
  have axis (s u v) (h : j (s,u,v) ∈ range f) : u = halfLevel ∨ v = halfLevel := by
    rcases axes s (r (p u)) (r (d v)) (sub s u v).1.1 h with x|y
    · exact Or.inl (ep.injective (er.injective (by rw [x,hp,fix])))
    exact Or.inr (ed.injective (er.injective (by rw [y,hd,fix])))
  let g : LocalCrossing f U γ η := ⟨L,R,j,emb,h,v,fun s u v _ _ _ _ => axis s u v,
    range_subset_iff.mpr fun z => (sub z.1 z.2.1 z.2.2).1.2⟩
  refine ⟨g,range_subset_iff.mpr (fun z => (sub z.1 z.2.1 z.2.2).2),FlatAxes.strips g ?_⟩
  have eq : q ∘ g.chart = fun z : T × I × I =>
      G.k (z.1,w (r (p z.2.1)),w (r (d z.2.2))) := funext fun z => proj z.1 _ _
  rw [eq]
  exact flat.restrict (aw.comp (ar.comp ap)) (aw.comp (ar.comp ad))

end
end WeakSakuma
end
end

/-! ## FieldExist -/
section

/-!
# Compatible transverse frames at the vertices

Choose a single frame at each common endpoint of the two incident
segments. No extension to the interiors of those segments is needed.
-/
@[expose] public section
namespace WeakSakuma.Position.Decomposition
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}
    (D : Decomposition K v W Z)

private theorem endpoint_frame (inj : u.Coherent K) (x : Coords V) :
    ∃ F : Coords V, ∀ i, x = D.a i ∨ x = D.b i → Frame u v i.val.1 i.val.2 x F := by
  by_cases endp : ∃ i, x = D.a i ∨ x = D.b i
  · obtain ⟨i,hi⟩ := endp
    obtain ⟨j,ne,hj,inc⟩ := D.neighbor i x hi
    have next (k) (e : x = D.a k ∨ x = D.b k) :
        ∃ y, x = D.a k ∧ y = D.b k ∨ x = D.b k ∧ y = D.a k :=
      e.elim (fun a => ⟨_,.inl ⟨a,rfl⟩⟩) (fun b => ⟨_,.inr ⟨b,rfl⟩⟩)
    obtain ⟨y,ey⟩ := next i hi
    obtain ⟨z,ez⟩ := next j hj
    obtain ⟨F,fi,fj⟩ := (D.adjacent inj i j ne.symm x y z ey ez).1
    refine ⟨F,fun k hk => ?_⟩
    rcases inc k hk with rfl|rfl
    · exact fi
    · exact fj
  exact ⟨0,fun i hi => (endp ⟨i,hi⟩).elim⟩

theorem field_exists (inj : u.Coherent K) : ∃ G, D.Field u G := by
  choose G good using D.endpoint_frame inj
  exact ⟨G,good⟩

end
end WeakSakuma.Position.Decomposition
end
end

/-! ## BlendGerm -/
section

/-!
# Projected crossing germs with finite-plane joining strips
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower Filter
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X] [T2Space X] {K : Tower.Complex V}
  {U : Set X} {q : X → R3} {f : StandardDisk → X} {v : V → R3}
  {e : StandardDisk ≃ₜ ↥K.points} {W : Set V} {u : Orientation V}
  {D : Decomposition K v W (doubleCoords e f)} {G : Coords V → Coords V}

omit [T2Space X] in
theorem Decomposition.Field.flat_germ (h : D.Field u G) (inj : u.Coherent K)
    (lin : ∀ z, q (f z) = affine v (e z))
    {γ η : T → StandardDisk} (C : CappedPair f U γ η) :
    ∃ g : ProjectedGerm q f γ η, FlatAxes g.k := by
  letI : Fintype (Pieces K (doubleCoords e f)) := Fintype.ofFinite _
  obtain ⟨L,cL,zero,paste⟩ := paste_blend D.a D.b D.cover D.ne D.meet G
  have law : D.Blended G L := paste
  obtain ⟨δ,small,near⟩ := ((h.shift law).and (blend_local D.a D.b D.cover D.meet
    (fun x => combine v x.1) (fun x => combine v (G x).1) (fun x => combine v (G x).2)
    h.mixed (h.turn inj))).exists
  have local' := near (clippedTube v δ L) (law.form δ)
  let r := signedLevel
  have cr : Continuous r := continuous_subtype_val.sub continuous_const
  have ir : Injective r := fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  have rh : r halfLevel = 0 := sub_self _
  let x (s) := pairCoords e (γ s,η s)
  have cx : Continuous x := (e.continuous.comp C.emb.continuous).subtype_val.prodMk
    (e.continuous.comp C.cont).subtype_val
  have ix : Injective x := fun s t h =>
    C.emb.injective (e.injective (Subtype.ext (congrArg Prod.fst h)))
  have mem (s) : x s ∈ doubleCoords e f :=
    ⟨(γ s,η s),⟨fun h => disjoint_left.mp C.dis (mem_range_self s) ⟨s,h.symm⟩,(C.agree s).symm⟩,rfl⟩
  have cg : Continuous (L ∘ Prod.map x r) :=
    cL.comp_continuous (cx.prodMap cr) (fun p => ⟨mem p.1,signedLevel_mem p.2⟩)
  let A (p : T × I) : ↥K.points :=
    ⟨(x p.1).1 + δ • (L (x p.1,r p.2)).1,(small _ (mem p.1) _ (signedLevel_mem p.2)).1⟩
  let B (p : T × I) : ↥K.points :=
    ⟨(x p.1).2 + δ • (L (x p.1,r p.2)).2,(small _ (mem p.1) _ (signedLevel_mem p.2)).2⟩
  have ca : Continuous A := ((cx.fst.comp continuous_fst).add
    ((continuous_const_smul δ).comp cg.fst)).subtype_mk _
  have cb : Continuous B := ((cx.snd.comp continuous_fst).add
    ((continuous_const_smul δ).comp cg.snd)).subtype_mk _
  have left (s) : (e.symm ∘ A) (s,halfLevel) = γ s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [A,rh,zero _ (mem s),Prod.fst_zero,smul_zero,add_zero]; rfl)
  have right (s) : (e.symm ∘ B) (s,halfLevel) = η s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [B,rh,zero _ (mem s),Prod.snd_zero,smul_zero,add_zero]; rfl)
  let w := Prod.map x (Prod.map r r)
  have cw : Continuous w := cx.prodMap (cr.prodMap cr)
  have iw : Injective w := ix.prodMap (ir.prodMap ir)
  have cv : Continuous (combine v) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have ck : Continuous (clippedTube v δ L ∘ w) :=
    ((cv.comp (cx.fst.comp continuous_fst)).add
      ((continuous_const_smul δ).comp (cv.comp (cg.fst.comp (continuous_fst.prodMk continuous_snd.fst))))).add
      ((continuous_const_smul δ).comp (cv.comp (cg.snd.comp (continuous_fst.prodMk continuous_snd.snd))))
  have cz : combine v (0 : V → ℝ) = 0 := by simp [combine]
  refine ⟨⟨e.symm ∘ A,e.symm ∘ B,e.symm.continuous.comp ca,e.symm.continuous.comp cb,
    left,right,
    clippedTube v δ L ∘ w,ck,?_,?_,?_⟩,law.flat_axes δ x mem⟩
  · intro s t
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + δ • combine v (L (x s,r t)).1 + δ •
      combine v (L (x s,r halfLevel)).2 = combine v ((x s).1 + δ • (L (x s,r t)).1)
    rw [rh,zero _ (mem s),Prod.snd_zero,cz,smul_zero,add_zero,motion_combine]
  · intro s t
    have eq : combine v (x s).1 = combine v (x s).2 :=
      (lin (γ s)).symm.trans ((congrArg q (C.agree s).symm).trans (lin (η s)))
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + δ • combine v (L (x s,r halfLevel)).1 + δ •
      combine v (L (x s,r t)).2 = combine v ((x s).2 + δ • (L (x s,r t)).2)
    rw [rh,zero _ (mem s),Prod.fst_zero,cz,smul_zero,add_zero,eq,motion_combine]
  intro s
  obtain ⟨O,ho,inj⟩ := local' _ (mem s)
  have hh : w (s,halfLevel,halfLevel) = (x s,0,0) := by
    change (x s,r halfLevel,r halfLevel) = _
    rw [rh]
  rw [← hh] at ho
  refine ⟨w ⁻¹' O,cw.continuousAt.preimage_mem_nhds ho,?_⟩
  exact fun a ha b hb h => iw (inj (show w a ∈ _ from ⟨ha,mem a.1⟩)
    (show w b ∈ _ from ⟨hb,mem b.1⟩) h)

end
end WeakSakuma.Position
end
end

/-! ## InducedVertex -/
section

/-!
# Extending vertex cochains from an induced nerve

The edge coboundary is a sum over the two endpoint labels. Extending
a vertex assignment by zero on the omitted labels therefore recovers
its coboundary on every included edge, with no ordering requirement.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {V X : Type} (U : V → Set X)

theorem sum_endpoints (S : Skeleton) (v : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2)
    (ends : ∀ a i, i ∈ (E a).val ↔ i = v (S.left a) ∨ i = v (S.right a))
    (f : V → Bit) (a : Fin S.e) :
    S.d₀ (f ∘ v) a = ∑ i ∈ (E a).val, f i := by
  classical
  have eq : (E a).val = {v (S.left a),v (S.right a)} := by
    ext i
    simp [ends]
  have ne : v (S.left a) ≠ v (S.right a) := by
    intro h
    have count := (E a).property.1
    simp [eq,h] at count
  change f (v (S.left a)) + f (v (S.right a)) = _
  simp [eq,ne]

theorem induced_vertex (W : Set V) (S B : Skeleton) (v : Fin S.v ≃ V) (v' : Fin B.v ≃ ↥W)
    (E : Fin S.e ≃ Overlap U 2) (E' : Fin B.e ≃ Overlap (induced U W) 2)
    (ends : ∀ a i, i ∈ (E a).val ↔ i = v (S.left a) ∨ i = v (S.right a))
    (ends' : ∀ a i, i ∈ (E' a).val ↔ i = v' (B.left a) ∨ i = v' (B.right a))
    (y : Vec B.v) : ∃ z : Vec S.v, S.d₀ z ∘ indexMap U W E E' = B.d₀ y := by
  classical
  let f (i : V) : Bit := if h : i ∈ W then y (v'.symm ⟨i,h⟩) else 0
  let g (i : ↥W) : Bit := f i.val
  have eq : g ∘ v' = y := by
    funext a
    simp [g,f]
  refine ⟨f ∘ v,?_⟩
  funext a
  rw [Function.comp_apply,sum_endpoints U S v E ends,index_apply]
  change (∑ i ∈ (E' a).val.map (Embedding.subtype (· ∈ W)), f i) = _
  rw [Finset.sum_map]
  exact (sum_endpoints (induced U W) B v' E' ends' g a).symm.trans (by rw [eq])

end
end WeakSakuma.Terminal
end
end

/-! ## BoundaryDiskChain -/
section

/-!
# The boundary surface at the terminal level

Every cycle on this boundary bounds there. At every boundary edge
there are two faces. The marked curve can therefore be filled
using only boundary triangles.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal Module
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

/-- Use the cycle-filling hypothesis for a marked source disk.
Only edges of boundary triangles and marked edges are needed. -/
theorem surface_data (N : Numbered D.star) (cf : Continuous F)
    (out : range H.curve ⊆ H.interiorSetᶜ) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∃ L, N.sk.thin L ∧
      N.sk.ExactOn L (N.sk.usedEdges L ∪ D.asLoop.curveEdges N.sk N.v) := by
  obtain ⟨W,bd⟩ := D.boundary
  obtain ⟨B⟩ := numbered (induced D.star W) (fun i => D.asLoop.star_nonempty i.val)
  obtain ⟨cov,faces⟩ := overlap_full_cover _ B.sk B.v B.E B.T B.ends B.sides
    (fun i => D.asLoop.star_nonempty i.val) (D.boundary_cofaces charts bd)
  have tet := D.vertex_cofaces cf charts
  obtain ⟨i,_⟩ := D.K.star_exists D.e (H.curve 0)
  have : Nonempty (Overlap D.star 4) := ⟨(tet i).choose⟩
  have pair := D.coface_pair cf charts bd
  obtain ⟨ex,two⟩ := N.sharp B pair (D.tetra_connected cf charts)
    (N.nerve.exact_of_equiv N.v D.star_exact) ⟨N.v.symm i⟩ (D.link_exact cf charts) tet cov faces
  let e : Fin B.sk.e ↪ Fin N.sk.e := N.edges B
  let b : Fin B.sk.f ↪ Fin N.sk.f := N.faces B
  let L := Finset.univ.map b
  have sides (t) : N.sk.sidesOf (b t) = (B.sk.sidesOf t).map e :=
    index_sides_eq D.star W N.sk B.sk N.E N.T B.E B.T N.sides B.sides t
  have side (a t) (ha : a ∈ N.sk.sidesOf (b t)) : a ∈ range e := by
    rw [sides] at ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact ⟨i,rfl⟩
  refine ⟨L,?_,?_⟩
  · intro a
    change ((Finset.univ.map b).filter fun t => a ∈ N.sk.sidesOf t).card ≤ 2
    rw [Finset.filter_map,Finset.card_map]
    by_cases ha : a ∈ range e
    · obtain ⟨u,rfl⟩ := ha
      simpa [sides] using (two u).le
    simp [fun t => mt (side a t) ha]
  intro x h
  have hx : N.sk.d₁ x ∘ b = 0 := funext fun t => h _ (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩)
  rw [N.restrict_chain B x] at hx
  obtain ⟨y,hy⟩ := B.sk.allExact_iff.mp ex (LinearMap.mem_ker.mpr hx)
  obtain ⟨z,hz⟩ := induced_vertex D.star W N.sk B.sk N.v B.v N.E B.E N.ends B.ends y
  refine ⟨z,?_⟩
  intro a ha
  suffices a ∈ range e by
    obtain ⟨u,rfl⟩ := this
    exact congrFun (hz.trans hy) u
  rcases Finset.mem_union.mp ha with ht|hc
  · obtain ⟨t,ht,hs⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ht
    exact side a u hs
  obtain ⟨_,⟨s,rfl⟩,hl,hr⟩ := (D.asLoop.mem_curveEdges N.sk N.v a).mp hc
  have inc := (D.mark_bd bd _).mp (out (mem_range_self s))
  apply (index_range D.star W N.E B.E a).mpr
  intro j hj
  rcases (N.ends a j).mp hj with rfl|rfl
  · exact inc hl
  · exact inc hr

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## Brackets -/
section


/-!
# Generic slopes and contacts on a parameter interval

At a nonexceptional value of a real function, every relative neighborhood of
every occurrence contains values strictly above and strictly below it. The
exceptional set is countable even for discontinuous functions. Applying this
to a ratio requires continuity only to keep the denominator of constant sign.

A bracket may contain a whole interval of zeros. Its two endpoint signs
therefore give separate accessible zeros, which need not agree.
-/
@[expose] public section
namespace Tame.Directions
open Set Topology TopologicalSpace

/-- The endpoints are ordered by the signs of `h`, with either parameter order. -/
def Bracket (I : Set ℝ) (g h : ℝ → ℝ) : Prop :=
  ∃ u ∈ I, ∃ v ∈ I, (∀ t ∈ uIcc u v, 0 < g t) ∧ h u < 0 ∧ 0 < h v

/-- All relative local extremum values are among the suprema and infima
of the images of the traces of a countable basis. -/
theorem two_sided_except (I : Set ℝ) (f : ℝ → ℝ) :
    ∃ Bad : Set ℝ, Bad.Countable ∧ ∀ m ∉ Bad, ∀ t ∈ I, f t = m →
      ∀ U ∈ 𝓝 t, (∃ u ∈ U ∩ I, f u < m) ∧ (∃ v ∈ U ∩ I, m < f v) := by
  let low := fun U : Set ℝ => sInf (f '' (U ∩ I))
  let high := fun U : Set ℝ => sSup (f '' (U ∩ I))
  have c := countable_countableBasis ℝ
  refine ⟨_, (c.image low).union (c.image high), ?_⟩
  intro m hm t ht he U hU
  obtain ⟨V, hV, htV, hVU⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp hU
  have hmV : m ∈ f '' (V ∩ I) := ⟨t, ⟨htV, ht⟩, he⟩
  constructor
  · by_contra no
    have least : IsLeast (f '' (V ∩ I)) m := by
      refine ⟨hmV, ?_⟩
      rintro _ ⟨u, ⟨hu, huI⟩, rfl⟩
      exact le_of_not_gt fun lt => no ⟨u, ⟨hVU hu, huI⟩, lt⟩
    exact hm (.inl ⟨V, hV, least.csInf_eq⟩)
  · by_contra no
    have greatest : IsGreatest (f '' (V ∩ I)) m := by
      refine ⟨hmV, ?_⟩
      rintro _ ⟨v, ⟨hv, hvI⟩, rfl⟩
      exact le_of_not_gt fun lt => no ⟨v, ⟨hVU hv, hvI⟩, lt⟩
    exact hm (.inr ⟨V, hV, greatest.csSup_eq⟩)

/-- The witnesses can be chosen so the entire intervening interval lies
in any prescribed relative neighborhood of the contact. -/
theorem segments_except {a b : ℝ} (f : ℝ → ℝ) :
    ∃ Bad : Set ℝ, Bad.Countable ∧ ∀ m ∉ Bad, ∀ t ∈ Icc a b, f t = m →
      ∀ W ∈ 𝓝[Icc a b] t, ∃ u ∈ Icc a b, ∃ v ∈ Icc a b,
        uIcc u v ⊆ W ∧ f u < m ∧ m < f v := by
  obtain ⟨Bad, hc, H⟩ := two_sided_except (Icc a b) f
  refine ⟨Bad, hc, ?_⟩
  intro m hm t ht he W hW
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp hW
  obtain ⟨⟨u, ⟨hu, huI⟩, lu⟩, ⟨v, ⟨hv, hvI⟩, lv⟩⟩ :=
    H m hm t ht he _ (Metric.ball_mem_nhds t hr)
  rw [Real.ball_eq_Ioo] at hu hv hs
  refine ⟨u, huI, v, hvI, ?_, lu, lv⟩
  exact (subset_inter (ordConnected_Ioo.uIcc_subset hu hv) (uIcc_subset_Icc huI hvI)).trans hs

/-- For every nonexceptional slope, each nonzero contact admits a bracket
on the same half-ray side of the origin. -/
theorem bracket_except {a b : ℝ} {x y : ℝ → ℝ}
    (_cx : ContinuousOn x (Icc a b)) (cy : ContinuousOn y (Icc a b)) :
    ∃ Bad : Set ℝ, Bad.Countable ∧ ∀ m ∉ Bad, ∀ t ∈ Icc a b, x t = m*y t →
      (0 < y t → Bracket (Icc a b) y (fun s => x s - m*y s)) ∧
      (y t < 0 → Bracket (Icc a b) (fun s => -y s) (fun s => x s - m*y s)) := by
  obtain ⟨Bad, hc, H⟩ := segments_except (a := a) (b := b) (fun s => x s / y s)
  refine ⟨Bad, hc, ?_⟩
  intro m hm t ht he
  constructor
  · intro hy
    obtain ⟨u, hu, v, hv, hsgn, lu, lv⟩ :=
      H m hm t ht ((div_eq_iff hy.ne').mpr he) _
        ((cy t ht).preimage_mem_nhdsWithin (Ioi_mem_nhds hy))
    refine ⟨u, hu, v, hv, fun _ hs => hsgn hs, ?_, ?_⟩
    · exact sub_neg.mpr ((div_lt_iff₀ (hsgn left_mem_uIcc)).mp lu)
    · exact sub_pos.mpr ((lt_div_iff₀ (hsgn right_mem_uIcc)).mp lv)
  · intro hy
    obtain ⟨u, hu, v, hv, hsgn, lu, lv⟩ :=
      H m hm t ht ((div_eq_iff hy.ne).mpr he) _
        ((cy t ht).preimage_mem_nhdsWithin (Iio_mem_nhds hy))
    refine ⟨v, hv, u, hu, ?_, ?_, ?_⟩
    · rw [uIcc_comm]
      exact fun _ hs => neg_pos.mpr (hsgn hs)
    · exact sub_neg.mpr ((lt_div_iff_of_neg (hsgn right_mem_uIcc)).mp lv)
    · exact sub_pos.mpr ((div_lt_iff_of_neg (hsgn left_mem_uIcc)).mp lu)

/-- Reverse the sign convention and exchange the endpoints. -/
theorem Bracket.neg {I : Set ℝ} {g h : ℝ → ℝ} (br : Bracket I g h) :
    Bracket I g (fun s => -h s) := by
  obtain ⟨u, hu, v, hv, hg, lu, lv⟩ := br
  exact ⟨v, hv, u, hu, uIcc_comm u v ▸ hg, neg_neg_of_pos lv, neg_pos.mpr lu⟩

/-- The closure of the negative part meets the nonnegative part inside
the bracket. Continuity forces equality at their intersection. -/
theorem Bracket.zero_neg {a b : ℝ} {g h : ℝ → ℝ}
    (br : Bracket (Icc a b) g h) (ch : ContinuousOn h (Icc a b)) :
    ∃ t ∈ Icc a b, 0 < g t ∧ h t = 0 ∧
      t ∈ closure {s | s ∈ Icc a b ∧ 0 < g s ∧ h s < 0} := by
  obtain ⟨u, hu, v, hv, hg, lu, lv⟩ := br
  let N := {s | s ∈ Icc a b ∧ 0 < g s ∧ h s < 0}
  have sub := uIcc_subset_Icc hu hv
  have cover : uIcc u v ⊆ closure N ∪ (Icc a b ∩ h ⁻¹' Ici 0) := by
    intro s hs
    rcases lt_or_ge (h s) 0 with lt | ge
    · exact .inl (subset_closure ⟨sub hs, hg s hs, lt⟩)
    · exact .inr ⟨sub hs, ge⟩
  obtain ⟨t, ht, htN, _, ge⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_uIcc _ _
      isClosed_closure (ch.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      cover ⟨u, left_mem_uIcc, subset_closure ⟨hu, hg u left_mem_uIcc, lu⟩⟩
      ⟨v, right_mem_uIcc, hv, lv.le⟩
  have nonpos : closure N ⊆ Icc a b ∩ h ⁻¹' Iic 0 :=
    closure_minimal (fun _ hs => ⟨hs.1, hs.2.2.le⟩)
      (ch.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  exact ⟨t, sub ht, hg t ht, le_antisymm (nonpos htN).2 ge, htN⟩

/-- The positive part may approach a different zero of the same bracket. -/
theorem Bracket.zero_pos {a b : ℝ} {g h : ℝ → ℝ}
    (br : Bracket (Icc a b) g h) (ch : ContinuousOn h (Icc a b)) :
    ∃ t ∈ Icc a b, 0 < g t ∧ h t = 0 ∧
      t ∈ closure {s | s ∈ Icc a b ∧ 0 < g s ∧ 0 < h s} := by
  simpa only [neg_eq_zero, neg_neg_iff_pos] using br.neg.zero_neg ch.neg

end Tame.Directions
end
end

/-! ## Pyramid -/
section

/-! # Coordinates for a cone on a square -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Terminal HalfSquare
noncomputable section

def pyramid : Set R3 := {p | ‖p.2‖ ≤ p.1 ∧ p.1 ≤ 1}

abbrev Peak := ↥pyramid

def conePoint (b : Box) (t : I) : Peak :=
  ⟨(t.val,t.val • b.val),by
    refine ⟨?_,t.property.2⟩
    change ‖t.val • b.val‖ ≤ t.val
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_right t.property.1 (show ‖b.val‖ ≤ 1 by simpa only [Metric.mem_closedBall,dist_zero_right] using b.property)⟩

abbrev Finite3 (f : Peak → R3) : Prop := Tame.Poly.Writes univ Subtype.val f

end
end WeakSakuma
end
end

/-! ## PeakModel -/
section

/-! # The cone on the square as a compact quotient -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Terminal HalfSquare
noncomputable section

theorem cone_surj (p : Peak) : ∃ x t, conePoint x t = p := by
  have h : ‖p.val.2‖ ≤ p.val.1 := p.property.1
  have n : 0 ≤ p.val.1 := (norm_nonneg _).trans h
  let t : I := ⟨p.val.1,n,p.property.2⟩
  rcases n.eq_or_lt with e|pos
  · have eq : p.val.2 = 0 := norm_le_zero_iff.mp (h.trans_eq e.symm)
    refine ⟨⟨0,by simp⟩,t,Subtype.ext (Prod.ext rfl ?_)⟩
    change t.val • (0 : Plane) = p.val.2
    rw [smul_zero,eq]
  have ok : p.val.1⁻¹ • p.val.2 ∈ Metric.closedBall (0:Plane) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
    exact h
  refine ⟨⟨_,ok⟩,t,Subtype.ext (Prod.ext rfl ?_)⟩
  exact smul_inv_smul₀ pos.ne' _

theorem cone_eq (x y : Box) (t s : I) :
    conePoint x t = conePoint y s ↔ t = s ∧ (t ≠ 0 → x = y) := by
  constructor
  · intro h
    have e : t = s := Subtype.ext (congrArg (fun z : Peak => z.val.1) h)
    subst s
    refine ⟨rfl,fun nz => Subtype.ext ?_⟩
    have ne : t.val ≠ 0 := fun eq => nz (Subtype.ext eq)
    have k : t.val • x.val = t.val • y.val := congrArg (fun z : Peak => z.val.2) h
    rw [← inv_smul_smul₀ ne x.val,k,inv_smul_smul₀ ne]
  rintro ⟨rfl,imp⟩
  by_cases e : t = 0
  · apply Subtype.ext
    rw [e]
    simp [conePoint]
  rw [imp e]

theorem cone_quotient : IsQuotientMap (fun p : Box × I => conePoint p.1 p.2) := by
  have c : Continuous (fun p : Box × I => conePoint p.1 p.2) :=
    (continuous_snd.subtype_val.prodMk
      (continuous_snd.subtype_val.smul continuous_fst.subtype_val)).subtype_mk _
  refine c.isClosedMap.isQuotientMap c (fun p => ?_)
  obtain ⟨x,t,e⟩ := cone_surj p
  exact ⟨(x,t),e⟩

instance peakCompact : CompactSpace Peak :=
  isCompact_univ_iff.mp (cone_quotient.surjective.range_eq ▸ isCompact_range cone_quotient.continuous)

/-- Homogenize each affine chart of the base on the corresponding cone. -/
theorem cone_form (q : R3) (g : Box → R3) (form : BoxForm g)
    (k : Peak → R3) (ray : ∀ x t, k (conePoint x t) = (1 - t.val) • q + t.val • g x) : Finite3 k := by
  obtain ⟨d,⟨C,hC,h⟩,eq⟩ := form
  have := hC.fintype
  have u := Tame.Poly.Writes.ident (univ : Set Peak) Subtype.val
  apply Tame.Poly.Writes.select
    (fun (a : C) p => (1 - p.val.1) • q + (a.val.linear p.val.2 + p.val.1 • a.val 0))
    (fun a => (((Tame.Poly.Writes.const _ _ 1).sub u.fst).act q).add
      ((u.snd.post a.val.linear.toAffineMap).add (u.fst.act _)))
  intro p _
  obtain ⟨x,t,rfl⟩ := cone_surj p
  have hx : x.val ∈ slab := by
    simpa only [slab,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right] using x.property
  obtain ⟨a,ha,val⟩ := h _ hx
  refine ⟨⟨a,ha⟩,?_⟩
  rw [ray,← eq,val,id_eq,show a x.val = a.linear x.val + a 0 from congrFun a.decomp x.val]
  simp only [conePoint,map_smul,smul_add]

end
end WeakSakuma
end
end

/-! ## FlatSpan -/
section
@[expose] public section
namespace WeakSakuma
open Set Topology
noncomputable section
variable {X : Type} [TopologicalSpace X]
def FlatSpan (q : X → R3) (a : T → X) (U : Set X) : Prop :=
  ∃ e : StandardDisk → X, IsClosedEmbedding e ∧ (∀ s, e (diskBoundary s) = a s) ∧
    (∀ z : StandardDisk, ‖z.val‖ < 1 → e z ∈ U) ∧ FlatCover (range (q ∘ e)) 2

end
end WeakSakuma
end
end

/-! ## FlatCleared -/
section

/-!
# Composing local pushes while keeping finite plane covers

Once pushed off the boundary a point stays off it. Every point still on
the boundary stays fixed throughout the preceding moves.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {q : X → R3} {B C U V : Set X}

def KeepsPlanes (q : X → R3) (g : X → X) : Prop :=
  ∀ S : Set X, FlatCover (q '' S) 2 → FlatCover (q '' (g '' S)) 2

def FlatCleared (q : X → R3) (B C U : Set X) : Prop :=
  ∃ g : X → X, IsClosedEmbedding g ∧ KeepsPlanes q g ∧ EqOn g id C ∧
    ∀ x, g x ∈ B → g x = x ∧ (x ∈ U → x ∈ C)

theorem FlatCleared.mono (h : FlatCleared q B C V) (le : U \ C ⊆ V) : FlatCleared q B C U := by
  obtain ⟨f,e,p,fix,ok⟩ := h
  exact ⟨f,e,p,fix,fun x hx => ⟨(ok x hx).1,fun a => by_contra fun n => n ((ok x hx).2 (le ⟨a,n⟩))⟩⟩

theorem FlatCleared.union (l : FlatCleared q B C U) (r : FlatCleared q B C V) :
    FlatCleared q B C (U ∪ V) := by
  obtain ⟨f,ef,pf,fixf,hf⟩ := l
  obtain ⟨g,eg,pg,fixg,hg⟩ := r
  refine ⟨g ∘ f,eg.comp ef,?_,?_,?_⟩
  · intro S h
    rw [image_comp]
    exact pg _ (pf _ h)
  · intro x hx
    change g (f x) = x
    rw [show f x = x from fixf hx]
    exact fixg hx
  intro x h
  obtain ⟨eq,hr⟩ := hg (f x) h
  have h' : f x ∈ B := eq ▸ (show g (f x) ∈ B from h)
  obtain ⟨same,hl⟩ := hf x h'
  rw [same] at hr
  exact ⟨eq.trans same,fun a => a.elim hl hr⟩

theorem FlatCleared.cover {J : Type} {s : Set J} {A : J → Set X} (fin : s.Finite)
    (part : ∀ j ∈ s, FlatCleared q B C (A j)) : FlatCleared q B C (⋃ j ∈ s, A j) := by
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨id,.id,fun S h => by simpa using h,fun _ _ => rfl,fun _ _ => ⟨rfl,False.elim⟩⟩
  | @insert i s _ _ ih =>
    rw [biUnion_insert]
    exact (part i (mem_insert i s)).union (ih fun j hj => part j (mem_insert_of_mem i hj))

theorem FlatCleared.push {a : T → X} {f : StandardDisk → X}
    (h : FlatCleared q Uᶜ (range a) Uᶜ)
    (ef : IsClosedEmbedding f) (edge : ∀ s, f (diskBoundary s) = a s)
    (planes : FlatCover (range (q ∘ f)) 2) : FlatSpan q a U := by
  obtain ⟨g,eg,keep,fix,out⟩ := h
  refine ⟨g ∘ f,eg.comp ef,?_,?_,?_⟩
  · intro s
    rw [comp_apply,edge]
    exact fix (mem_range_self s)
  · intro z hz
    by_contra he
    obtain ⟨eq,s⟩ := out (f z) he
    obtain ⟨t,et⟩ := s (eq ▸ (show g (f z) ∈ Uᶜ from he))
    have e : diskBoundary t = z := ef.injective ((edge t).trans et)
    rw [← e,diskBoundary,diskPoint_norm] at hz
    simp at hz
  rw [range_comp,range_comp]
  rw [range_comp] at planes
  exact keep _ planes

end
end WeakSakuma
end
end

/-! ## FlatDescent -/
section

/-!
# Descent preserving finite plane covers

We can triangulate the projection anew at every level. The replacement
bands satisfy the same plane condition as the unmodified part.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Position Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U}

namespace Position
theorem Mesh.descend_flat (M : Mesh q D) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U) :
    FlatSpan q a U := by
  obtain ⟨E,protect,v,gen,lin⟩ := M.position two cq loc home op
  obtain ⟨u,inj⟩ := disk_orientation M.coord
  have data := Mesh.collision_data inj protect loc gen lin
  have t := AtMostTwo.proj two E.emb.injective
  obtain ⟨a,b,seg⟩ := data.pieces_exist
  let R : Decomposition M.K v M.W (doubleCoords M.coord E.shadow) := ⟨data,a,b,seg⟩
  obtain ⟨G,field⟩ := R.field_exists inj
  obtain ⟨L,inst,γ,η,pair,sep,locus⟩ := R.capped inj field protect t
  refine flat_resolve pair sep locus ?_ E.continuous E.edge E.inside
    (affine_planes v M.coord lin fun z => M.dim _ (M.coord z).property)
  intro i
  obtain ⟨g,flat⟩ := field.flat_germ inj lin (pair i)
  exact g.flat_local flat home op loc E.continuous t (pair i)

end Position

theorem flat_step (D : Upstairs p a U) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (ia : Injective a) (out : ∀ s, a s ∉ U) (lines : FlatCover (range (q ∘ a)) 1)
    (planes : FlatCover (range (q ∘ D.shadow)) 2) : FlatSpan q a U := by
  have edge : (q ∘ D.shadow) ∘ diskBoundary = q ∘ a := funext fun s => congrArg q (D.edge s)
  obtain ⟨T⟩ := Position.flat_disk (cq.comp D.continuous) (local_comp D.continuous D.locally loc)
    planes (by rw [edge]; exact lines)
  obtain ⟨M⟩ := TriangleMap.mesh (q:=q) (D:=D) T two ia out
  exact M.descend_flat two cq loc home op

end
end WeakSakuma
end
end

/-! ## PLLoose -/
section

/-!
# From a marked PL face to an exterior square

The parametrization of the face gives a square with the required rim
as a set. Its open square misses that rim by injectivity.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function HalfSquare Metric
noncomputable section

theorem PLFace.loose {X : Type} [TopologicalSpace X] {q : X → R3} {U B W : Set X}
    (h : PLFace q U B) (sub : U \ B ⊆ W) : LooseDisk q B W := by
  classical
  obtain ⟨f,ef,rf,bf,d,fd,ed⟩ := h
  let box (x : ↥slab) : Box := ⟨x.val,by
    rw [mem_closedBall,dist_zero_right]
    exact x.property⟩
  let g (x : Plane) := if hx : x ∈ slab then f (box ⟨x,hx⟩) else f (edge (square 0))
  have eq (x : Plane) (hx : x ∈ slab) : g x = f (box ⟨x,hx⟩) := dif_pos hx
  have proj (x : Plane) (hx : x ∈ slab) : d x = q (g x) := by
    rw [eq x hx]
    exact ed (box ⟨x,hx⟩)
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_restrict,
      show slab.domRestrict g = f ∘ box from funext fun x => eq _ x.property]
    exact ef.continuous.comp (continuous_subtype_val.subtype_mk _)
  · intro x hx y hy e
    rw [eq x hx,eq y hy] at e
    exact congrArg (fun z : Box => z.val) (ef.injective e)
  · exact fd.congr (fun x hx => proj x hx)
  · have rim_eq : g ∘ rim = (f ∘ edge) ∘ square :=
      funext fun s => eq _ (rim_norm s).le
    rw [rim_eq,square.surjective.range_comp,bf]
  intro x hx
  rw [eq x hx.le]
  apply sub
  rw [← rf,← bf]
  refine ⟨mem_range_self _,?_⟩
  rintro ⟨r,er⟩
  have e : r.val = x := congrArg (fun z : Box => z.val) (ef.injective er)
  have unit : ‖r.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using r.property
  exact hx.ne ((congrArg norm e).symm.trans unit)

end
end WeakSakuma.Terminal
end
end

/-! ## FlatLoose -/
section

/-!
# Realizing a spanning disk in finitely many planes

Mark the original polygonal boundary in an affine triangulation of the
disk. The face bounded by this cycle admits a PL square parametrization.
Composing it with the original embedding retains the exterior constraint.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Terminal
noncomputable section

theorem loose_of_marked {γ : T → StandardDisk} {f : StandardDisk → R3} {a : T → R3} {U : Set R3}
    (ef : IsClosedEmbedding f) (em : IsClosedEmbedding γ) (planes : FlatCover (range f) 2)
    (bd : FlatCover (range (f ∘ diskBoundary)) 1) (rimEq : f ∘ γ = a)
    (inside : ∀ z, z ∉ range γ → f z ∈ U) (lines : FiniteHulls (range a) 2) :
    LooseDisk id (range a) U := by
  obtain ⟨D,v,lin⟩ := disk_marked (γ := γ) ef.isEmbedding planes bd (by rw [rimEq]; exact lines)
  obtain ⟨N⟩ := numbered D.star D.star_nonempty
  obtain ⟨A,h⟩ := D.disk_piece N em (.inl ef.injective) lin
  let S := D.mark ⁻¹' N.cells A
  have sub : S \ range γ ⊆ f ⁻¹' U := fun z hz => inside z hz.2
  obtain ⟨g,cg,ig,form,bd,allow⟩ := h.loose sub
  refine ⟨f ∘ g,ef.continuous.comp_continuousOn cg,ef.injective.injOn.comp ig (mapsTo_univ _ _),
    form,?_,allow⟩
  rw [comp_assoc,range_comp,bd,← range_comp,rimEq]

theorem FlatSpan.loose {a : T → R3} {U : Set R3} (H : FlatSpan id a U)
    (lines : FiniteHulls (range a) 2) : LooseDisk id (range a) U := by
  obtain ⟨f,ef,edge,inside,planes⟩ := H
  have rimEq : f ∘ diskBoundary = a := funext edge
  refine loose_of_marked ef (boundary_emb.continuous.isClosedEmbedding boundary_emb.injective)
    planes (by rw [rimEq]; exact lines.flat_cover) rimEq ?_ lines
  intro z hz
  obtain ⟨⟨s,t⟩,rfl⟩ := diskPoint_surjective z
  have pos : 0 < t.val := t.property.1.lt_of_ne fun eq =>
    hz ⟨s,by rw [show t = 0 from Subtype.ext eq.symm]; rfl⟩
  exact inside _ (by rw [diskPoint_norm]; exact sub_lt_self _ pos)

end
end WeakSakuma
end
end

/-! ## FlatTerminal -/
section

/-!
# A single spanning disk on the terminal boundary

Minimize one filling in the boundary triangles. Affineness on the tower
simplices puts its projection in finitely many planes, independently of
the parametrization of the disk.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

include D in
theorem flat_boundary (cf : Continuous F)
    (em : IsClosedEmbedding H.curve) (sub : range H.curve ⊆ H.interiorSetᶜ)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∃ g : StandardDisk → H.B.X, IsClosedEmbedding g ∧
      (∀ s, g (diskBoundary s) = H.curve s) ∧
      FlatCover (range ((P.e ∘ H.r.q) ∘ g)) 2 := by
  obtain ⟨N⟩ := numbered D.star D.asLoop.star_nonempty
  obtain ⟨L,thin,fill⟩ := D.surface_data N cf sub charts
  obtain ⟨A,h⟩ := D.asLoop.pl_piece N em thin fill (q := 0) (w := 0) (.inr rfl) (by simp)
  obtain ⟨g,eg,rg,bg⟩ := FlatLoop.prescribe em h
  refine ⟨g,eg,bg,?_⟩
  obtain ⟨v,hv⟩ := D.project_cells
  refine affine_planes v (fun z => D.e.symm (g z)) (fun z => ?_) (fun z => ?_)
  · have h := hv (D.e.symm (g z))
    rw [Homeomorph.apply_symm_apply] at h
    exact h
  have h := mem_range_self (f := g) z
  rw [rg] at h
  obtain ⟨_,t,_,k⟩ := h
  apply le_trans _ (le_of_eq ((ncard_coe_finset _).trans (N.T t).property.1))
  exact ncard_le_ncard fun i hi => k ((D.in_star_iff (g z) i).mpr hi)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## FlatTower -/
section

/-!
# Disk surgery by induction on surviving patch coincidences

At a full stage with a connected double cover, lift the disk and use
its image as the next stage. The cover breaks at least one surviving
coincidence. Apply the induction hypothesis to that smaller set, then
perform the ordinary flat surgery as the disk comes back down. At a
stage admitting no such cover, use the terminal disk directly.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Radial
noncomputable section

namespace Presentation
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}

set_option maxHeartbeats 2000000 in
theorem flat_tower_of_lines (P : Presentation F R) (cf : Continuous F)
    (poly : FlatCover (range (slope F m)) 1) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (sub : range f ⊆ exterior F R)
    (top : ∀ H : P.Rise f, FlatSpan (P.e ∘ H.r.q) H.curve H.interiorSet) :
    FlatSpan id (slope F m) (F '' Tube)ᶜ := by
  obtain ⟨g,cg,down⟩ := P.coordinates h.cont sub
  obtain ⟨n,⟨L⟩⟩ := StarGraph.exists_of_three (K := P.K) (a := 1/8) cg
    (by norm_num) (by norm_num) P.dim
  let _ : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  let _ : ContractibleSpace ↥L.block := L.contractible cg
  let l := L.graph ∘ diskBoundary
  have base (s) : P.e (L.stage.f (l s)) = slope F m s := (down _).trans (h.boundary s)
  have inj : Injective (L.stage.f ∘ l) := fun {s t} e =>
    em.injective ((base s).symm.trans ((congrArg P.e e).trans (base t)))
  have out (s) : L.stage.f (l s) ∉ P.openPart := by
    intro e
    exact e.2 ((base s).symm ▸ slope_in F m s)
  let C := coincidences (imageStage L.stage) L.cell
  have conn : ∀ i, IsPreconnected (C i) := L.cell_coincidences L.inter_preconnected
  have disk (B : Stage ↥L.block) (full : Full B) (tr : Tracks C B) (r : Projection L.stage B) :
      FlatSpan (P.e ∘ r.q) (B.f ∘ l) (regularPart r.q P.openPart) := by
    induction count : (alive C B).card using Nat.strong_induction_on generalizing B with
    | ind k ih =>
      by_cases next : ∃ p : ConnectedCover B.X, p.Two
      case neg =>
        exact top ⟨g,cg,down,n,L,B,⟨full,fun p two => next ⟨p,two⟩,tr⟩,r⟩
      obtain ⟨p,two⟩ := next
      obtain ⟨w,cw,proj⟩ := contractible_lift p.cov p.onto B.f B.cf
      let W : Stage ↥L.block := { X := p.E, f := w, cf := cw }
      let A := imageStage W
      let rise : Ascent B A :=
        ⟨p,Subtype.val,continuous_subtype_val,Subtype.val_injective,proj,full⟩
      let v : A.X → B.X := p.q ∘ Subtype.val
      have cv : Continuous v := p.cov.continuous.comp continuous_subtype_val
      let s : Projection L.stage A := ⟨r.q ∘ v,r.cont.comp cv,
        fun x => (congrArg r.q (proj x)).trans (r.proj x)⟩
      obtain ⟨d,ed,bd,od,fd⟩ := ih _ ((tr.decrease conn rise).trans_eq count) A
        (imageStage_full W) (tr.up conn rise) s rfl
      have li := L.locally_injective full tr r
      have reg := regularPart_down r.cont li cv P.openPart
      have eu : IsClosedEmbedding (Subtype.val : A.X → p.E) :=
        (isCompact_range cw).isClosed.isClosedEmbedding_subtypeVal
      let up : Upstairs p (B.f ∘ l) (regularPart r.q P.openPart) := {
        d := Subtype.val ∘ d
        emb := eu.comp ed
        edge := fun z => (congrArg v (bd z)).trans (proj _)
        inside := fun z hz => reg (od z hz) }
      obtain ⟨ia,oa⟩ := rim_at_level r l P.openPart inj out
      have rim : (P.e ∘ r.q) ∘ (B.f ∘ l) = slope F m := funext fun z =>
        (congrArg P.e (r.proj (l z))).trans (base z)
      have loc : IsLocalHomeomorphOn (P.e ∘ r.q) (regularPart r.q P.openPart) :=
        (P.euclidean cf).comp (fun _ h => h.2) (fun _ h => h.1)
      exact flat_step (q := P.e ∘ r.q) up two (P.emb.continuous.comp r.cont)
        (li.comp_left P.emb.injective) loc (regularPart_open r.cont (P.op cf)) ia oa
        (by rw [rim]; exact poly) fd
  let r : Projection L.stage (imageStage L.stage) :=
    ⟨Subtype.val,continuous_subtype_val,fun _ => rfl⟩
  obtain ⟨d,ed,bd,od,fd⟩ := disk _ (imageStage_full _) (tracks_initial _ _ L.cell_cover) r
  have eg : IsEmbedding (P.e ∘ r.q) := P.emb.comp IsEmbedding.subtypeVal
  refine ⟨P.e ∘ r.q ∘ d,(eg.comp ed.isEmbedding).continuous.isClosedEmbedding
    (eg.injective.comp ed.injective),?_,fun z hz => (od z hz).1.2,fd⟩
  intro s
  exact (congrArg (P.e ∘ r.q) (bd s)).trans (base s)

end Presentation
end
end WeakSakuma
end
end

/-! ## PeakFlat -/
section

/-!
# Planar covers under finite affine formulas on the pyramid

Use the same finite family argument for a projected graph and for a
map on the pyramid. The affine inverse formulas apply up to the boundary
since the pyramid is the closure of its interior.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

open Tame.Poly
namespace Finite3
variable {f : Peak → R3}

theorem flat_image (h : Finite3 f) {S : Set Peak}
    (flat : FlatCover (Subtype.val '' S : Set R3) 2) : FlatCover (f '' S) 2 := by
  exact flat.select_affine (h.mono (subset_univ _))

private theorem pyramid_regular : closure (interior pyramid) = pyramid := by
  have cv : Convex ℝ pyramid := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
    constructor
    · change ‖a • x.2 + b • y.2‖ ≤ a * x.1 + b * y.1
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    change a * x.1 + b * y.1 ≤ 1
    exact (add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')).trans
      hab.le
  have ne : (interior pyramid).Nonempty := by
    let U : Set R3 := {p | ‖p.2‖ < p.1 ∧ p.1 < 1}
    have op : IsOpen U := (isOpen_lt continuous_snd.norm continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)
    have sub : U ⊆ pyramid := fun _ h => ⟨h.1.le,h.2.le⟩
    exact ⟨(1/2,0),interior_maximal sub op (by norm_num [U])⟩
  have cl : IsClosed pyramid := (isClosed_le continuous_snd.norm continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)
  rw [cv.closure_interior_eq_closure_of_nonempty_interior ne,cl.closure_eq]

theorem flat_preimage (h : Finite3 f) (cf : Continuous f) (inj : Injective f)
    {S : Set Peak} (flat : FlatCover (f '' S) 2) :
    FlatCover (Subtype.val '' S : Set R3) 2 := by
  let g : R3 → R3 := extend Subtype.val f 0
  have eq (p : Peak) : g p.val = f p := Subtype.val_injective.extend_apply _ _ p
  have form := inverse_map (k := g) h (fun p _ => eq p)
  rw [image_univ,Subtype.range_val] at form
  have c : ContinuousOn g pyramid := by
    rw [continuousOn_iff_continuous_domRestrict,show pyramid.domRestrict g = f from funext eq]
    exact cf
  have i : InjOn g pyramid := by
    intro a ha b hb e
    exact congrArg Subtype.val (inj ((eq ⟨a,ha⟩).symm.trans (e.trans (eq ⟨b,hb⟩))))
  obtain ⟨A,fin,w⟩ := Tame.Poly.inverse form c i pyramid_regular.ge
  apply flat.select_affine
  exact ⟨A,fin,fun p _ => by simpa only [eq p,id_eq] using w p.val p.property⟩

end Finite3
end
end WeakSakuma
end
end

/-! ## PeakClear -/
section

/-!
# Clearing one unmarked open star

Moving height halfway to one is affine, leaves the opposite face
fixed and sends every other point into the interior.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {q : X → R3} {B C U : Set X}
  {j : Peak → X} {r : Peak → Peak} {g : X → X}

theorem peak_preserves (fj : Finite3 (q ∘ j)) (cj : Continuous (q ∘ j))
    (ij : Injective (q ∘ j)) (fr : Finite3 (Subtype.val ∘ r))
    (inside : ∀ p, g (j p) = j (r p)) (outside : ∀ x, x ∉ interior (range j) → g x = x) :
    KeepsPlanes q g := by
  intro S h
  have flat : FlatCover ((q ∘ j) '' (j ⁻¹' S)) 2 :=
    h.mono (by rintro _ ⟨p,hp,rfl⟩; exact ⟨j p,hp,rfl⟩)
  have p := fr.flat_image (fj.flat_preimage cj ij flat)
  rw [image_comp] at p
  apply (h.union (fj.flat_image p)).mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  by_cases a : x ∈ range j
  · obtain ⟨u,rfl⟩ := a
    rw [inside]
    exact .inr ⟨r u,⟨u,hx,rfl⟩,rfl⟩
  rw [outside x (fun b => a (interior_subset b))]
  exact .inl ⟨x,hx,rfl⟩

theorem peak_clear [T2Space X] (ej : IsEmbedding j) (fj : Finite3 (q ∘ j))
    (cj : Continuous (q ∘ j)) (ij : Injective (q ∘ j))
    (side : ∀ p, ‖p.val.2‖ < p.val.1 → j p ∉ B)
    (star : ∀ p, j p ∈ U ↔ p.val.1 < 1)
    (int : U ⊆ interior (range j)) (avoid : Disjoint U C) :
    FlatCleared q B C U := by
  let r : Peak → Peak := fun p => ⟨((p.val.1+1)/2,p.val.2),
    p.property.1.trans (by
      rw [le_div_iff₀ zero_lt_two,mul_two]
      exact add_le_add le_rfl p.property.2),by
      rw [div_le_iff₀ zero_lt_two,mul_two]
      exact add_le_add p.property.2 le_rfl⟩
  have cr : Continuous r :=
    ((continuous_subtype_val.fst.add continuous_const).div_const _ |>.prodMk
      continuous_subtype_val.snd).subtype_mk _
  have ir : Injective r := by
    intro p w h
    have t : (p.val.1+1)/2 = (w.val.1+1)/2 := congrArg (fun x : Peak => x.val.1) h
    exact Subtype.ext (Prod.ext (add_right_cancel ((div_left_inj₀ two_ne_zero).mp t)) (congrArg (fun x : Peak => x.val.2) h : (r p).val.2 = (r w).val.2))
  have fr : Finite3 (Subtype.val ∘ r) := by
    have w := Tame.Poly.Writes.ident (univ : Set Peak) Subtype.val
    apply (((w.fst.add (Tame.Poly.Writes.const _ _ 1)).mul (1/2)).prod w.snd).congr
    intro p _
    exact Prod.ext (by change 1/2*(p.val.1+1) = (p.val.1+1)/2; rw [one_div,inv_mul_eq_div]) rfl
  have fixed (p) (h : j p ∉ U) : r p = p := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (p.val.1+1)/2 = p.val.1
    rw [le_antisymm p.property.2 (le_of_not_gt (mt (star p).mpr h)),add_self_div_two]
  obtain ⟨g,eg,inside,outside⟩ := BoundaryPush.extend_box ej cr ir
    (fun p hp => fixed p (fun h => hp (int h)))
  have stays (x) (h : x ∉ U) : g x = x := by
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inside,fixed p h]
    exact outside x (fun hx => a (interior_subset hx))
  refine ⟨g,eg,peak_preserves fj cj ij fr inside outside,
    fun x hx => stays x (fun h => disjoint_left.mp avoid h hx),?_⟩
  intro x hx
  have off : x ∉ U := by
    intro mem
    obtain ⟨p,rfl⟩ := interior_subset (int mem)
    rw [inside] at hx
    exact side (r p) (p.property.1.trans_lt (left_lt_add_div_two.mpr ((star p).mp mem))) hx
  exact ⟨stays x off,fun h => (off h).elim⟩

end
end WeakSakuma
end
end

/-! ## SecureBracket -/
section


/-!
# Persistence of a bracket under a small change of slope

Compactness controls the distance from the origin along the whole parameter
interval. Strict endpoint signs give an independent tolerance for the slope.
-/
@[expose] public section
namespace Tame.Directions
open Set

variable {a b : ℝ} {g h : ℝ → ℝ}

/-- The same two endpoints witness a bracket for all nearby slopes. Only
`g` needs to be continuous, since `h` is tested at those endpoints alone. -/
theorem Bracket.secure (br : Bracket (Icc a b) g h) (cg : ContinuousOn g (Icc a b))
    (_ch : ContinuousOn h (Icc a b)) :
    ∃ δ > 0, ∃ ε > 0, ∀ k : ℝ, |k| < ε →
      Bracket (Icc a b) (fun t => g t - δ) (fun t => h t - k*g t) := by
  obtain ⟨u, hu, v, hv, hg, hn, hp⟩ := br
  obtain ⟨d, hd, hlow⟩ :=
    isCompact_uIcc.exists_forall_le' (cg.mono (uIcc_subset_Icc hu hv)) hg
  obtain ⟨δ, hδ, hδd⟩ := exists_between hd
  have gu := hg u left_mem_uIcc
  have gv := hg v right_mem_uIcc
  have tol : 0 < min (-(h u / g u)) (h v / g v) :=
    lt_min (neg_pos.mpr (div_neg_of_neg_of_pos hn gu)) (div_pos hp gv)
  refine ⟨δ, hδ, _, tol, ?_⟩
  intro k hk
  obtain ⟨ku, kv⟩ := lt_min_iff.mp hk
  refine ⟨u, hu, v, hv, fun t ht => sub_pos.mpr (hδd.trans_le (hlow t ht)), ?_, ?_⟩
  · apply sub_neg.mpr
    apply (div_lt_iff₀ gu).mp
    simpa only [neg_neg] using (abs_lt.mp ku).1
  · exact sub_pos.mpr ((lt_div_iff₀ gv).mp (abs_lt.mp kv).2)

/-- On the opposite half-ray the change of slope is still measured using `g`. -/
theorem Bracket.secure_neg (br : Bracket (Icc a b) (fun t => -g t) h)
    (cg : ContinuousOn g (Icc a b)) (ch : ContinuousOn h (Icc a b)) :
    ∃ δ > 0, ∃ ε > 0, ∀ k : ℝ, |k| < ε →
      Bracket (Icc a b) (fun t => -g t - δ) (fun t => h t - k*g t) := by
  obtain ⟨δ, hδ, ε, hε, H⟩ := br.secure cg.neg ch
  refine ⟨δ, hδ, ε, hε, fun k hk => ?_⟩
  simpa only [neg_mul_neg] using H (-k) (by rwa [abs_neg])

end Tame.Directions
end
end

/-! ## SlopeIntervals -/
section


/-!
In a chart missing the negative horizontal ray, opposite directions have equal
slopes x/y on opposite sides of y = 0.  We use the connected components only
to fill intervals of slopes.  This does not require a continuous angle lift.
-/

@[expose] public section
namespace Tame.Directions

open Set

theorem avoid_countable {a b : ℝ} (h : a < b) {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ r, a < r ∧ r < b ∧ r ∉ Bad := by
  have hd : Dense (⋂ s ∈ Bad, ({s} : Set ℝ)ᶜ) :=
    dense_biInter_of_isOpen (fun _ _ => isClosed_singleton.isOpen_compl)
      bad (fun s _ => dense_compl_singleton s)
  obtain ⟨r, ⟨ha, hb⟩, hr⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr h)
  exact ⟨r, ha, hb, fun hbad => (mem_iInter₂.mp hr r hbad) rfl⟩

variable {X : Type*}

/-- If every line has a point strictly to its left, some upper slope lies
strictly below a lower slope. Otherwise a supremum gives a supporting line. -/
private theorem crossing_slopes (x y : X → ℝ) (pos : ∀ t, y t = 0 → 0 < x t)
    (cross : ∀ r : ℝ, ∃ z, x z - r * y z < 0)
    (neg : ∃ z, y z < 0) (posY : ∃ z, 0 < y z) :
    ∃ u v, 0 < y u ∧ y v < 0 ∧ x u / y u < x v / y v := by
  by_contra h
  let L : Set ℝ := {r | ∃ z, y z < 0 ∧ x z / y z = r}
  have upper (u : X) (hu : 0 < y u) : x u / y u ∈ upperBounds L := by
    rintro _ ⟨z, hz, rfl⟩
    exact le_of_not_gt fun lt => h ⟨u, z, hu, hz, lt⟩
  obtain ⟨v, hv⟩ := neg
  obtain ⟨u, hu⟩ := posY
  have ne : L.Nonempty := ⟨_, v, hv, rfl⟩
  have bd : BddAbove L := ⟨_, upper u hu⟩
  obtain ⟨z, hz⟩ := cross (sSup L)
  apply (sub_lt_zero.mp hz).not_ge
  rcases lt_trichotomy (y z) 0 with hn | he | hp
  · exact (div_le_iff_of_neg hn).mp (le_csSup bd ⟨z, hn, rfl⟩)
  · simpa [he] using (pos z he).le
  · exact (le_div_iff₀ hp).mp (csSup_le ne (upper z hp))

variable [TopologicalSpace X]

/-- Before an upper point can reach the horizontal axis or a larger slope
in its component, every intermediate slope must occur on the upper side. -/
private theorem upper_between (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (pos : ∀ t, y t = 0 → 0 < x t) (t z : X) (conn : z ∈ connectedComponent t)
    (ht : 0 < y t) (r : ℝ) (lt : x t / y t < r) (hz : y z ≤ 0 ∨ r < x z / y z) :
    ∃ w, 0 < y w ∧ x w / y w = r := by
  by_contra h
  let A : Set X := {w | 0 < y w ∧ x w < r * y w}
  let B : Set X := {w | y w < 0 ∨ r * y w < x w}
  have cr : Continuous (fun w => r * y w) := continuous_const.mul cy
  have oa : IsOpen A := (isOpen_lt continuous_const cy).inter (isOpen_lt cx cr)
  have ob : IsOpen B := (isOpen_lt cy continuous_const).union (isOpen_lt cr cx)
  have below (w : X) (hw : y w ≤ 0) : w ∈ B := by
    rcases hw.eq_or_lt with he | hn
    · exact Or.inr (by simpa [he] using pos w he)
    · exact Or.inl hn
  have cover : connectedComponent t ⊆ A ∪ B := by
    intro w _
    rcases le_or_gt (y w) 0 with hn | hp
    · exact Or.inr (below w hn)
    rcases lt_trichotomy (x w) (r * y w) with hl | he | hg
    · exact Or.inl ⟨hp, hl⟩
    · exact (h ⟨w, hp, (div_eq_iff hp.ne').mpr he⟩).elim
    · exact Or.inr (Or.inr hg)
  have bz : z ∈ B := by
    rcases le_or_gt (y z) 0 with hn | hp
    · exact below z hn
    · exact Or.inr ((lt_div_iff₀ hp).mp (hz.resolve_left hp.not_ge))
  obtain ⟨w, _, ⟨hw, hw'⟩, hn | hg⟩ := isPreconnected_connectedComponent A B oa ob cover
    ⟨t, mem_connectedComponent, ht, (div_lt_iff₀ ht).mp lt⟩ ⟨z, conn, bz⟩
  · exact hw.asymm hn
  · exact hw'.asymm hg

/-- Vary an upper slope within a strict bound to avoid a countable set. -/
private theorem upper_avoid (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (pos : ∀ t, y t = 0 → 0 < x t)
    (varies : ∀ t r, ∃ z ∈ connectedComponent t, x z ≠ r * y z)
    (u : X) (hu : 0 < y u) (d : ℝ) (hd : x u / y u < d)
    {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ w, 0 < y w ∧ x w / y w < d ∧ x w / y w ∉ Bad := by
  obtain ⟨z, hz, diff⟩ := varies u (x u / y u)
  suffices ∃ r, r < d ∧ r ∉ Bad ∧ ∃ w, 0 < y w ∧ x w / y w = r by
    obtain ⟨_, hr, good, w, hw, rfl⟩ := this
    exact ⟨w, hw, hr, good⟩
  rcases le_or_gt (y z) 0 with hn | hp
  · obtain ⟨r, hr, hr', good⟩ := avoid_countable hd bad
    exact ⟨r, hr', good, upper_between x y cx cy pos u z hz hu r hr (Or.inl hn)⟩
  have ne : x z / y z ≠ x u / y u := fun h => diff ((div_eq_iff hp.ne').mp h)
  rcases lt_or_gt_of_ne ne with lower | higher
  · obtain ⟨r, hr, hr', good⟩ := avoid_countable lower bad
    have rev := connectedComponent_eq_iff_mem.mp (connectedComponent_eq_iff_mem.mpr hz).symm
    exact ⟨r, hr'.trans hd, good, upper_between x y cx cy pos z u rev hp r hr (Or.inr hr')⟩
  · obtain ⟨r, hr, hr', good⟩ := avoid_countable (lt_min hd higher) bad
    exact ⟨r, (lt_min_iff.mp hr').1, good, upper_between x y cx cy pos u z hz hu r hr
      (Or.inr (lt_min_iff.mp hr').2)⟩

/-- In a horizontal chart with at most two components, a strict crossing of
every line and variation on each component force opposite rays even after
discarding countably many slopes. -/
theorem opposite_slopes (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (e : X) (ey : y e = 0) (pos : ∀ t, y t = 0 → 0 < x t)
    (few : ∀ u v : X, connectedComponent e = connectedComponent u ∨
      connectedComponent e = connectedComponent v ∨ connectedComponent u = connectedComponent v)
    (varies : ∀ t r, ∃ z ∈ connectedComponent t, x z ≠ r * y z)
    (cross : ∀ r : ℝ, ∃ z, x z - r * y z < 0)
    (neg : ∃ z, y z < 0) (posY : ∃ z, 0 < y z) {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ u v : X, 0 < y u ∧ y v < 0 ∧ x u / y u = x v / y v ∧ x u / y u ∉ Bad := by
  have pos' (t : X) (ht : -y t = 0) : 0 < x t := pos t (neg_eq_zero.mp ht)
  have varies' (t : X) (r : ℝ) : ∃ z ∈ connectedComponent t, x z ≠ r * -y z := by
    simpa only [mul_neg, neg_mul] using varies t (-r)
  obtain ⟨a, b, ha, hb, ab⟩ := crossing_slopes x y pos cross neg posY
  obtain ⟨u, hu, ub, goodU⟩ := upper_avoid x y cx cy pos varies a ha _ ab bad
  obtain ⟨v, hv, vu, goodV⟩ := upper_avoid x (fun i => -y i) cx cy.neg pos' varies'
    b (neg_pos.mpr hb) (-(x u / y u)) (by simpa only [div_neg] using neg_lt_neg ub)
    (bad.image (fun s => -s))
  rw [div_neg] at vu
  rcases few u v with eu | ev
  · obtain ⟨w, hw, eq⟩ := upper_between x y cx cy pos u e
      (connectedComponent_eq_iff_mem.mp eu) hu _ (neg_lt_neg_iff.mp vu) (Or.inl ey.le)
    refine ⟨w, v, hw, neg_pos.mp hv, eq, ?_⟩
    rw [eq]
    exact fun h => goodV ⟨_, h, (div_neg _).symm⟩
  · have witness : ∃ z ∈ connectedComponent v, 0 ≤ y z := by
      rcases ev with ev | uv
      · exact ⟨e, connectedComponent_eq_iff_mem.mp ev, ey.ge⟩
      · exact ⟨u, connectedComponent_eq_iff_mem.mp uv, hu.le⟩
    obtain ⟨z, hz, hz'⟩ := witness
    obtain ⟨w, hw, eq⟩ := upper_between x (fun i => -y i) cx cy.neg pos' v z hz hv
      (-(x u / y u)) (by rwa [div_neg]) (Or.inl (neg_nonpos.mpr hz'))
    rw [div_neg, neg_inj] at eq
    exact ⟨u, w, hu, neg_pos.mp hw, eq.symm, goodU⟩

end Tame.Directions
end
end

/-! ## SurroundMargin -/
section


/-!
# Stability of surrounding under displacement of the center

For a fixed set of points, the centers admitting a supporting line form a
closed set. Project the closed incidence relation along the compact space
of unit normals. Neither compactness nor continuity of the family is needed.
-/
@[expose] public section
namespace Tame.Directions
open Set

theorem surround_margin {T : Type*} (g h : T → ℝ)
    (sur : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∃ z, a*g z + b*h z < 0) :
    ∃ ε > 0, ∀ x y : ℝ, |x| < ε → |y| < ε →
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∃ z, a*(g z - x) + b*(h z - y) < 0 := by
  let E := Metric.sphere (0 : ℝ × ℝ) 1
  letI : CompactSpace E := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := (ℝ × ℝ) × ↥E
  let Bad := ⋂ z : T, {p : X | 0 ≤
    p.2.val.1 * (g z - p.1.1) + p.2.val.2 * (h z - p.1.2)}
  have c : Continuous (fun p : X => p.2.val) := continuous_snd.subtype_val
  have closed : IsClosed Bad :=
    isClosed_iInter fun z => isClosed_le continuous_const
      ((c.fst.mul (continuous_const.sub continuous_fst.fst)).add
        (c.snd.mul (continuous_const.sub continuous_fst.snd)))
  have good : (0 : ℝ × ℝ) ∈ (Prod.fst '' Bad)ᶜ := by
    rintro ⟨⟨p,w⟩,hw,hp⟩
    change p = 0 at hp
    subst p
    have ne : w.val.1 ≠ 0 ∨ w.val.2 ≠ 0 := by
      by_contra! h0
      have eq : w.val = 0 := Prod.ext h0.1 h0.2
      have hn : ‖w.val‖ = 1 := by simp [E]
      simp [eq] at hn
    obtain ⟨z,hz⟩ := sur _ _ ne
    have hb := mem_iInter.mp hw z
    change 0 ≤ w.val.1 * (g z - 0) + w.val.2 * (h z - 0) at hb
    exact hz.not_ge (by simpa using hb)
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp
    (isClosedMap_fst_of_compactSpace Bad closed).isOpen_compl 0 good
  refine ⟨ε, hε, ?_⟩
  intro x y hx hy a b hab
  have p : (x,y) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using And.intro hx hy
  have ne : (a,b) ≠ (0 : ℝ × ℝ) :=
    fun eq => hab.elim (fun ha => ha (congrArg Prod.fst eq)) (fun hb => hb (congrArg Prod.snd eq))
  have hp : 0 < ‖(a,b)‖ := norm_pos_iff.mpr ne
  have unit : ‖(a,b)‖⁻¹ • (a,b) ∈ E := by
    change dist (‖(a,b)‖⁻¹ • (a,b)) (0 : ℝ × ℝ) = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  by_contra! no
  apply ball p
  refine ⟨((x,y),⟨_,unit⟩), mem_iInter.mpr (fun z => ?_),rfl⟩
  change 0 ≤ ‖(a,b)‖⁻¹ * a * (g z - x) + ‖(a,b)‖⁻¹ * b * (h z - y)
  simpa only [mul_add, ← mul_assoc] using mul_nonneg (inv_nonneg.mpr hp.le) (no z)

end Tame.Directions
end
end

/-! ## VertexLink -/
section

/-! # The link of a vertex in the terminal triangulation -/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation) (v : D.V)

abbrev Neighbor := LinkVertex D.star v

def linkMark (x : ↥(D.opposite v)) : Set (D.Neighbor v) :=
  {i | x.val ∈ D.star i.val}

abbrev linkProjection (x : ↥(D.opposite v)) : R3 := P.e (H.r.q x.val)

theorem neighbor_of_mem {x : ↥(D.opposite v)} {i : D.V} (h : x.val ∈ D.star i) :
    i ≠ v ∧ (D.star v ∩ D.star i).Nonempty :=
  ⟨fun e => x.property.2 (e ▸ h), x.property.1.imp fun _ hy => ⟨hy.1,hy.2 i h⟩⟩

theorem link_ne (x : ↥(D.opposite v)) : (D.linkMark v x).Nonempty := by
  obtain ⟨i,hi⟩ := D.K.star_exists D.e x.val
  exact ⟨⟨i,D.neighbor_of_mem v (x := x) hi⟩,hi⟩

/-- A support condition on the opposite face can be read on the link. -/
theorem link_support (A : Set (D.Neighbor v)) (B : Set D.V)
    (mem : ∀ i : D.Neighbor v, i ∈ A ↔ i.val ∈ B) (x : ↥(D.opposite v)) :
    D.linkMark v x ⊆ A ↔ {i | x.val ∈ D.star i} ⊆ B := by
  constructor
  · intro h i hi
    exact (mem ⟨i,D.neighbor_of_mem v (x := x) hi⟩).mp (h hi)
  exact fun h i hi => (mem i).mpr (h hi)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## VertexEuler -/
section

/-!
# The full link of a boundary vertex

Dropping the chosen vertex identifies the triangles through it with link
edges. Their two possible coface counts distinguish the boundary edges.
The link cover already gives exactness on its edges.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)
    (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (hv : v ∈ W) (N : Numbered (linkFamily D.star v))
include cf charts bd hv

omit hv in
theorem vertex_pair (t : {s : Overlap D.star 3 // v ∈ s.val}) :
    (Finset.univ.filter fun a => vertex_edges D.star v N t ∈ N.sk.sidesOf a).card =
      if (↑t.val.val : Set D.V) ⊆ W then 1 else 2 := by
  rw [incident_count,D.coface_pair cf charts bd]

private theorem vertex_free : N.sk.free Finset.univ := by
  obtain ⟨x,hx⟩ := D.asLoop.star_nonempty v
  obtain ⟨t,h,sub⟩ := D.boundary_extend charts bd x (singleton_nonempty v)
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hv)
  refine ⟨vertex_edges D.star v N ⟨t,h (mem_singleton _)⟩,?_⟩
  rw [incident_count,D.coface_pair cf charts bd,if_pos sub]

theorem vertex_exact :
    N.sk.free Finset.univ ∧ N.sk.thin Finset.univ ∧
      N.sk.ExactOn Finset.univ (N.sk.usedEdges Finset.univ) := by
  have free := D.vertex_free cf charts v bd hv N
  refine ⟨free,?_,?_⟩
  · intro i
    obtain ⟨t,rfl⟩ := (vertex_edges D.star v N).surjective i
    rw [D.vertex_pair cf charts v bd N t]
    split <;> decide
  have ex := N.nerve.exact_of_equiv N.v (D.link_exact cf charts v)
  intro x hx
  obtain ⟨y,hy⟩ := ex x (fun t => hx t (Finset.mem_univ _))
  exact ⟨y,fun i _ => hy i⟩

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
end

/-! ## VertexRim -/
section

/-!
# The rim of a boundary vertex link

Each point in the opposite complex lies under a tetrahedron through
the vertex. On the boundary the same argument uses an induced triangle.
The edges obtained by deleting the vertex from those triangles are
exactly the odd-incidence edges of the link.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_rim (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W)
    (N : Numbered (linkFamily D.star v)) :
    (D.linkMark v) ⁻¹' N.cells Finset.univ = univ ∧
    (D.linkMark v) ⁻¹' N.border Finset.univ = {x : ↥(D.opposite v) | x.val ∈ H.interiorSetᶜ} := by
  let E := vertex_edges D.star v N
  have rim (t : {s : Overlap D.star 3 // v ∈ s.val}) :
      E t ∈ N.sk.faceBoundary Finset.univ ↔ (↑t.val.val : Set D.V) ⊆ W := by
    simp only [E,Skeleton.faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,
      D.vertex_pair cf charts v bd N t]
    split_ifs with h
    · exact iff_of_true (by decide) h
    exact iff_of_false (by decide) h
  have edge (t : {s : Overlap D.star 3 // v ∈ s.val}) :=
    D.link_support v (↑(N.E (E t)).val) (↑t.val.val) (fun i => by
      rw [show N.E (E t) = Overlap.dropVertex D.star v t by simp [E,vertex_edges]; rfl]
      exact Finset.mem_subtype)
  constructor
  · apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,sub⟩ := x.property.1
    obtain ⟨s,hs⟩ := D.point_coface cf charts y
    let t : {s : Overlap D.star 4 // v ∈ s.val} := ⟨s,hs v hy⟩
    let i := vertex_faces D.star v N t
    refine ⟨D.link_ne v x,i,Finset.mem_univ _,?_⟩
    exact (D.link_support v (↑(N.T i).val) (↑t.val.val) (fun j => by
      rw [show N.T i = Overlap.dropVertex D.star v t by simp [i,vertex_faces]; rfl]
      exact Finset.mem_subtype) x).mpr
      (fun k hk => hs k (sub k hk))
  ext x
  change _ ↔ x.val ∈ H.interiorSetᶜ
  rw [D.mark_bd bd]
  constructor
  · rintro ⟨_,i,hi,sub⟩
    obtain ⟨t,rfl⟩ := E.surjective i
    exact ((edge t x).mp sub).trans ((rim t).mp hi)
  intro hx
  obtain ⟨y,hy,sub⟩ := x.property.1
  obtain ⟨t,inc,part⟩ := D.boundary_extend charts bd y
    (A := insert v {i | x.val ∈ D.star i}) (insert_nonempty _ _)
    (insert_subset hy (fun i h => sub i h)) (insert_subset hv hx)
  let u : {s : Overlap D.star 3 // v ∈ s.val} := ⟨t,inc (mem_insert _ _)⟩
  exact ⟨D.link_ne v x,E u,(rim u).mpr part,(edge u x).mpr
    (fun _ hi => inc (mem_insert_of_mem v hi))⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## VertexChart -/
section

/-!
# Affine charts on the face opposite a vertex

The three vertices of an overlap in the link lie in a common tetrahedron
with the chosen vertex. Realize their closed triangle by barycentric
coordinates, then restrict its codomain to the opposite face.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_chart
    (v : D.V) [DecidableEq (D.Neighbor v)]
    (t : Overlap (linkFamily D.star v) 3) {a b c : D.Neighbor v}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : t.val = {a,b,c}) :
    ∃ t : Simplicial.Chart (D.linkMark v) a b c, SimplexForm (D.linkProjection v ∘ t.f) := by
  let p : D.Neighbor v → D.V := fun i => i.val
  have pinj : Injective p := Subtype.val_injective
  obtain ⟨x,hx⟩ := t.property.2
  rw [eq] at hx
  simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at hx
  have nodes : ∀ i ∈ ({p a,p b,p c} : Set D.V), x ∈ D.star i :=
    forall_mem_insert.mpr ⟨hx.1.2,forall_mem_insert.mpr ⟨hx.2.1.2,
      forall_mem_singleton.mpr hx.2.2.2⟩⟩
  obtain ⟨u,lin⟩ := D.project_cells
  obtain ⟨ch,form⟩ := D.K.chart_form D.e (f := P.e ∘ H.r.q) lin
    (pinj.ne ab) (pinj.ne ac) (pinj.ne bc) x nodes
  have opp (w : Simplex) : ch.f w ∈ D.opposite v := by
    refine ⟨⟨x,hx.1.1,fun i hi => nodes i ((ch.mem w).2 hi)⟩,?_⟩
    intro hv
    have h : v ∈ ({p a,p b,p c} : Set D.V) := (ch.mem w).2 hv
    simp only [mem_insert_iff,mem_singleton_iff] at h
    exact h.elim (Ne.symm a.property.1)
      (fun h => h.elim (Ne.symm b.property.1) (Ne.symm c.property.1))
  let g := (D.opposite v).codRestrict ch.f opp
  have emb : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp ch.emb
  have labels (w : Simplex) (i : D.Neighbor v) :
      i ∈ D.linkMark v (g w) ↔
        (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨ (i = b ∧ w.val.1 ≠ 0) ∨
          (i = c ∧ w.val.2 ≠ 0) := by
    simpa only [pinj.eq_iff] using! ch.labels w (p i)
  refine ⟨⟨ab,ac,bc,g,emb,?_,labels⟩,form⟩
  rw [show range g = Subtype.val ⁻¹' range ch.f from range_codRestrict opp,ch.image]
  ext y
  exact and_congr (iff_of_true (D.asLoop.mark_nonempty y.val) (D.link_ne v y))
    (D.link_support v {a,b,c} {p a,p b,p c} (fun i => by
      simp only [mem_insert_iff,mem_singleton_iff,p,Subtype.val_inj]) y).symm

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## VertexDisk -/
section

/-!
# The opposite link at a boundary vertex is a PL disk

The link triangles are precisely the tetrahedra through the vertex.
Their incidence numbers, exactness and dual connectedness allow
disk recognition with the projected affine triangle charts.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_disk (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W) :
    PLFace (D.linkProjection v) univ {x : ↥(D.opposite v) | x.val ∈ H.interiorSetᶜ} := by
  obtain ⟨N⟩ := numbered (linkFamily D.star v) (fun i => i.property.2)
  obtain ⟨free,thin,exactOn⟩ := D.vertex_exact cf charts v bd hv N
  have dual : N.sk.dualConnected Finset.univ := by
    let E := vertex_faces D.star v N
    obtain ⟨s,hs⟩ := D.vertex_cofaces cf charts v
    refine ⟨⟨E ⟨s,hs⟩,Finset.mem_univ _⟩,?_⟩
    rintro C ⟨i,hi⟩ sub
    obtain ⟨j,_,hj⟩ := Finset.exists_of_ssubset sub
    by_contra bad
    -- Membership in C is constant across each triangle containing v.
    have same := D.constant_on_stars cf charts {v} (by simp)
      (by simpa using! D.K.star_open D.e v) (by simpa using! D.K.star_preconnected D.e v)
      (fun u h => E ⟨u,h (mem_singleton v)⟩ ∈ C) (by
        intro a u b w t ht ha hb
        have edge := vertex_sides D.star v N ⟨t,ht (mem_singleton v)⟩
        apply propext
        have step {k l} (sk : vertex_edges D.star v N ⟨t,ht (mem_singleton v)⟩ ∈ N.sk.sidesOf k)
            (sl : vertex_edges D.star v N ⟨t,ht (mem_singleton v)⟩ ∈ N.sk.sidesOf l)
            (ck : k ∈ C) : l ∈ C :=
          by_contra fun n => bad ⟨_,k,ck,l,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,n⟩,sk,sl⟩
        have sa := (edge ⟨a,u (mem_singleton v)⟩).mpr ha
        have sb := (edge ⟨b,w (mem_singleton v)⟩).mpr hb
        exact ⟨step sa sb,step sb sa⟩)
    have eq := same _ (singleton_subset_iff.mpr (E.symm i).property)
      _ (singleton_subset_iff.mpr (E.symm j).property)
    change (E (E.symm i) ∈ C) = (E (E.symm j) ∈ C) at eq
    rw [E.apply_symm_apply,E.apply_symm_apply] at eq
    exact hj (eq.mp hi)
  have inj : Injective (D.linkProjection v) :=
    fun x y e => Subtype.ext (D.closedStar_inj v x.property.1 y.property.1 e)
  obtain ⟨all,rim⟩ := D.vertex_rim cf charts v bd hv N
  letI : DecidableEq (D.Neighbor v) := fun a b => Classical.propDecidable (a = b)
  have disk := N.pl_recognize (D.linkMark v) (D.linkProjection v) (.inl inj)
    (fun t => D.vertex_chart v (N.T t)) dual free thin exactOn
  rwa [all,rim] at disk

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## VertexRay -/
section

/-!
# The closed star as a cone

The vertex coordinate determines the radial parameter. Away from the
vertex, normalizing all other coordinates recovers the opposite point.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal unitInterval
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation) (v : D.V)

theorem starRay_prod :
    Continuous (fun p : ↥(D.opposite v) × I => D.starRay v p.1.val p.1.property.1 p.2) :=
  D.continuous_starRay v continuous_fst.subtype_val continuous_snd (fun p => p.1.property.1)

theorem starRay_inj (u w : ↥(D.opposite v)) (s t : I)
    (eq : D.starRay v u.val u.property.1 s = D.starRay v w.val w.property.1 t) :
    s = t ∧ (s ≠ 0 → u = w) := by
  have st : s = t := by
    have ht := congrArg (fun x => (D.e.symm x).val v) eq
    simp only [D.starRay_height] at ht
    exact Subtype.ext (sub_right_injective ht)
  refine ⟨st,?_⟩
  subst t
  intro nz
  have pos : s.val ≠ 0 := fun e => nz (Subtype.ext e)
  apply Subtype.ext
  apply D.e.symm.injective
  ext i
  have hi := congrArg (fun x => (D.e.symm x).val i) eq
  simp only [D.starRay_coord,add_right_inj] at hi
  exact mul_left_cancel₀ pos hi

theorem starRay_exists (ne : Nonempty ↥(D.opposite v)) (x : H.B.X) (h : x ∈ D.star v) :
    ∃ (u : ↥(D.opposite v)) (t : I), D.starRay v u.val u.property.1 t = x := by
  let p := D.e.symm x
  by_cases hp : p = D.tip v
  · obtain ⟨u⟩ := ne
    exact ⟨u,0,by rw [starRay_zero,starTip,← hp]; exact D.e.apply_symm_apply _⟩
  have small : p.val v < 1 := by
    have h := (StarGraph.common_le p (D.tip v) v).trans_lt (Position.common_lt hp)
    simpa [tip,Tower.Complex.vertex,min_lt_iff] using h
  let b (i : D.V) := if i = v then p.val v else 0
  have b0 (i) : 0 ≤ b i := ite_nonneg (D.K.nonneg _ p.property v) le_rfl
  have le (i) : b i ≤ p.val i := by
    by_cases h : i = v
    · simp [b,h]
    simpa only [b,ite_eq_right h] using D.K.nonneg _ p.property i
  have mass : ∑ i, b i = p.val v := by simp [b]
  have lt := mass.trans_lt small
  let a := Position.trim p b b0 le lt
  let t : I := ⟨1 - ∑ i, b i,sub_nonneg.mpr lt.le,sub_le_self _ (Finset.sum_nonneg fun i _ => b0 i)⟩
  have off := Position.trim_support b0 le lt
  have oa : D.e a ∈ D.opposite v := by
    refine ⟨⟨x,h,?_⟩,?_⟩
    · intro i hi
      rw [D.in_star_iff,D.e.symm_apply_apply] at hi
      exact (D.in_star_iff x i).mpr (mt (off i) hi)
    rw [D.in_star_iff,D.e.symm_apply_apply]
    simp [a,Position.trim,b]
  refine ⟨⟨D.e a,oa⟩,t,?_⟩
  apply D.e.symm.injective
  ext i
  rw [D.starRay_coord,D.e.symm_apply_apply]
  change (1 - t.val) * (if i = v then 1 else 0) + t.val * ((p.val i - b i) / t.val) = p.val i
  rw [mul_div_cancel₀ _ (show t.val ≠ 0 from (sub_pos.mpr lt).ne')]
  simp [b,t,mass,mul_ite]

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## TerminalFlatPush -/
section

/-!
# Moving the marked boundary disk into the interior

The marked curve is a full subcomplex. Its complement in the
boundary is covered by open stars of unmarked boundary vertices.
Each of these stars can be moved by the same affine push in its cone.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f}

namespace Triangulation
open HalfSquare
variable (D : H.Triangulation)

theorem clear_vertex (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ)
    (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W)
    (avoid : Disjoint (D.star v) (range H.curve)) :
    FlatCleared (P.e ∘ H.r.q) H.interiorSetᶜ (range H.curve) (D.star v) := by
  obtain ⟨b,eb,rb,rim,form⟩ := D.vertex_disk cf charts v bd hv
  -- Parameterize the closed star by its cone, identifying precisely the apex.
  let g : C(Box × I,H.B.X) := ⟨fun p => D.starRay v (b p.1).val (b p.1).property.1 p.2,
    (D.starRay_prod v).comp ((eb.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let r : C(Box × I,Peak) := ⟨fun p => conePoint p.1 p.2,cone_quotient.continuous⟩
  have q : IsQuotientMap r := cone_quotient
  have fact : FactorsThrough g r := by
    rintro ⟨x,t⟩ ⟨y,s⟩ eq
    obtain ⟨rfl,h⟩ := (cone_eq x y t s).mp eq
    by_cases ht : t = 0
    · simp [g,ht]
    rw [h ht]
  let j := q.lift g fact
  have eq (x t) : j (conePoint x t) = D.starRay v (b x).val (b x).property.1 t :=
    DFunLike.congr_fun (q.lift_comp g fact) (x,t)
  have ij : Injective j := by
    intro p q h
    obtain ⟨x,t,rfl⟩ := cone_surj p
    obtain ⟨y,s,rfl⟩ := cone_surj q
    rw [eq,eq] at h
    obtain ⟨ts,hxy⟩ := D.starRay_inj v (b x) (b y) t s h
    exact (cone_eq x y t s).mpr ⟨ts,fun nz => eb.injective (hxy nz)⟩
  have star (p : Peak) : j p ∈ D.star v ↔ p.val.1 < 1 := by
    obtain ⟨x,t,rfl⟩ := cone_surj p
    rw [eq,D.starRay_in_star]
    rfl
  have mem (p : Peak) : j p ∈ D.closedStar v := by
    rcases p.property.2.eq_or_lt with h|h
    · obtain ⟨x,t,rfl⟩ := cone_surj p
      rw [eq,show t = 1 from Subtype.ext h,D.starRay_one]
      exact (b x).property.1
    exact ⟨_,(star p).mpr h,fun _ h => h⟩
  have fj : Finite3 ((P.e ∘ H.r.q) ∘ j) := by
    apply cone_form (P.e (H.r.q (D.starTip v))) _ form
    intro x t
    simp only [comp_apply,eq,linkProjection]
    exact D.starRay_projection _ _ _ _
  have side (p : Peak) (lt : ‖p.val.2‖ < p.val.1) : j p ∉ H.interiorSetᶜ := by
    intro boundary
    obtain ⟨x,t,rfl⟩ := cone_surj p
    change ‖t.val • x.val‖ < t.val at lt
    have ht := (norm_nonneg _).trans_lt lt
    rw [eq,D.mark_bd bd] at boundary
    have base : b x ∈ range (b ∘ edge) := by
      rw [rim]
      apply (D.mark_bd bd _).mpr
      intro i hi
      have ne := (D.neighbor_of_mem v (x := b x) hi).1
      apply boundary
      rw [mem_ofPred_eq,D.in_star_iff,D.starRay_coord,ite_eq_right ne,mul_zero,zero_add]
      exact mul_ne_zero ht.ne' ((D.in_star_iff _ _).mp hi)
    obtain ⟨z,hz⟩ := base
    have h : ‖(edge z).val‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using! z.property
    rw [← show edge z = x from eb.injective hz,norm_smul_of_nonneg ht.le,h,mul_one] at lt
    exact lt_irrefl _ lt
  refine peak_clear (j.continuous.isClosedEmbedding ij).isEmbedding fj
    ((P.emb.continuous.comp H.r.cont).comp j.continuous)
    (fun x y h => ij (D.closedStar_inj v (mem x) (mem y) h)) side star
    (interior_maximal ?_ (D.K.star_open D.e v)) avoid
  intro z hz
  have ne : Nonempty ↥(D.opposite v) := ⟨b ⟨0,by simp⟩⟩
  obtain ⟨u,t,rfl⟩ := D.starRay_exists v ne z hz
  obtain ⟨x,rfl⟩ := (range_eq_univ.mp rb) u
  exact ⟨conePoint x t,eq x t⟩

include D in
theorem clear_boundary (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    FlatCleared (P.e ∘ H.r.q) H.interiorSetᶜ (range H.curve) H.interiorSetᶜ := by
  obtain ⟨W,bd⟩ := D.boundary
  obtain ⟨M,mark⟩ := D.marked
  have covered : H.interiorSetᶜ \ range H.curve ⊆ ⋃ v ∈ W \ M, D.star v := by
    rintro x ⟨hx,off⟩
    obtain ⟨i,hi,ne⟩ := not_subset.mp (mt (D.mark_bd mark x).mpr off)
    exact mem_iUnion₂.mpr ⟨i,⟨(D.mark_bd bd x).mp hx hi,ne⟩,hi⟩
  apply FlatCleared.mono _ covered
  refine FlatCleared.cover (toFinite (W \ M)) (fun v hv =>
    D.clear_vertex cf charts v bd hv.1 (disjoint_left.mpr ?_))
  exact fun x h m => hv.2 ((D.mark_bd mark x).mp m h)

end Triangulation

theorem flat_top (H : P.Rise f) (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (ad : P.Adapted m)
    (b : range f ⊆ Metric.ball (0 : R3) R) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    FlatSpan (P.e ∘ H.r.q) H.curve H.interiorSet := by
  have mark : range H.curve ⊆ H.interiorSetᶜ := by
    rintro _ ⟨s,rfl⟩
    change ¬ H.disk (diskBoundary s) ∈ H.interiorSet
    rw [H.proper h b]
    simp
  obtain ⟨D⟩ := H.triangulate h em ad
  obtain ⟨g,eg,rim,planes⟩ := D.flat_boundary cf (H.embedded h em) mark charts
  exact (D.clear_boundary cf charts).push eg rim planes

end
end WeakSakuma.Presentation.Rise
end
end

end
