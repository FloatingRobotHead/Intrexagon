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

end
