module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.Foundations
public import Intrexagon.TrefoilGeometry
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.PLLimit -/
section

/-!
# Approximation on compact sets, in both directions

The approximants are homeomorphisms with finitely many affine formulas
on each compact set. The two members of a pair must be inverse maps.
-/
namespace Tame.PL
open Filter Topology Set Metric
noncomputable section

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def Pieces (f : U → V) : Prop :=
  ∀ K : Set U, IsCompact K → ∃ s : Set (U →ᵃ[ℝ] V),
    s.Finite ∧ ∀ x ∈ K, ∃ a ∈ s, f x = a x

theorem Pieces.single (a : U →ᵃ[ℝ] V) : Pieces a :=
  fun K _ => ⟨{a},finite_singleton _,fun _ _ => ⟨a,rfl,rfl⟩⟩

theorem Pieces.comp {f : U → V} {g : V → W} (q : Pieces g) (p : Pieces f)
    (c : Continuous f) : Pieces (g ∘ f) := by
  intro K k
  obtain ⟨s,fs,a⟩ := p K k
  obtain ⟨t,ft,b⟩ := q _ (k.image c)
  refine ⟨image2 (fun x y => y.comp x) s t,fs.image2 _ ft,?_⟩
  intro x hx
  obtain ⟨u,hu,e⟩ := a x hx
  obtain ⟨v,hv,d⟩ := b (f x) (mem_image_of_mem f hx)
  exact ⟨v.comp u,mem_image2.mpr ⟨u,hu,v,hv,rfl⟩,d.trans (congrArg v e)⟩

theorem Pieces.choose {f g h : U → V} (p : Pieces f) (q : Pieces g)
    (r : ∀ x, h x = f x ∨ h x = g x) : Pieces h := by
  intro K k
  obtain ⟨s,fs,a⟩ := p K k
  obtain ⟨t,ft,b⟩ := q K k
  refine ⟨s ∪ t,fs.union ft,?_⟩
  intro x hx
  rcases r x with e|e
  · obtain ⟨u,hu,d⟩ := a x hx
    exact ⟨u,Or.inl hu,e.trans d⟩
  obtain ⟨u,hu,d⟩ := b x hx
  exact ⟨u,Or.inr hu,e.trans d⟩

def Both (f : U ≃ₜ V) : Prop := Pieces f ∧ Pieces f.symm

def pair (f : U ≃ₜ V) : C(U,V) × C(V,U) :=
  (⟨f,f.continuous⟩,⟨f.symm,f.symm.continuous⟩)

variable {f : U ≃ₜ V} {g : V ≃ₜ W}

theorem Both.symm (p : Both f) : Both f.symm := ⟨p.2,p.1⟩

theorem Both.trans (p : Both f) (q : Both g) : Both (f.trans g) :=
  ⟨q.1.comp p.1 f.continuous,p.2.comp q.2 g.symm.continuous⟩

theorem linear (A : U ≃L[ℝ] V) : Both A.toHomeomorph :=
  ⟨Pieces.single A.toLinearEquiv.toLinearMap.toAffineMap,
   Pieces.single A.symm.toLinearEquiv.toLinearMap.toAffineMap⟩

end
end Tame.PL
end

/-! ## Intrexagon.Rising -/
section

/-!
# Lattice operations on changes of one coordinate

The maximum in the forward coordinate is the minimum in the inverse
coordinate. Only changes with exactly the same base are combined.
-/
namespace Tame.PL
open Set
noncomputable section
variable {V : Type*} [NormedAddCommGroup V]

structure Rising (F : (ℝ × V) ≃ₜ (ℝ × V)) : Prop where
  base : ∀ x, (F x).2 = x.2
  lt : ∀ x y, x.2 = y.2 → x.1 < y.1 → (F x).1 < (F y).1

namespace Rising
variable {F G : (ℝ × V) ≃ₜ (ℝ × V)}

theorem iff_lt (f : Rising F) (x y : ℝ × V) (h : x.2 = y.2) :
    (F x).1 < (F y).1 ↔ x.1 < y.1 := by
  refine ⟨fun e => ?_,f.lt x y h⟩
  rcases lt_trichotomy x.1 y.1 with a|a|a
  · exact a
  · exact ((congrArg (fun p => (F p).1) (Prod.ext a h)).not_lt e).elim
  exact (f.lt y x h.symm a).not_ge e.le |>.elim

theorem symm (f : Rising F) : Rising F.symm := by
  have r (x : ℝ × V) : (F.symm x).2 = x.2 := by
    simpa using (f.base (F.symm x)).symm
  refine ⟨r,fun x y e h => ?_⟩
  apply (f.iff_lt _ _ (by rw [r,r,e])).mp
  simpa using h

theorem le (f : Rising F) (x y : ℝ × V) (e : x.2 = y.2) :
    (F x).1 ≤ y.1 ↔ x.1 ≤ (F.symm y).1 := by
  rw [← not_lt,← not_lt,← f.iff_lt (F.symm y) x
    ((f.symm.base y).trans e.symm),F.apply_symm_apply]

theorem lt_inv (f : Rising F) (x y : ℝ × V) (e : x.2 = y.2) :
    (F x).1 < y.1 ↔ x.1 < (F.symm y).1 := by
  rw [← f.iff_lt x (F.symm y) (e.trans (f.symm.base y).symm), F.apply_symm_apply]

variable [NormedSpace ℝ V]

/-- A homeomorphism realizing the two opposite lattice operations at once. -/
theorem join (f : Rising F) (g : Rising G) (pf : Both F) (pg : Both G) :
    ∃ H : (ℝ × V) ≃ₜ (ℝ × V), Rising H ∧ Both H ∧
      (∀ x, (H x).1 = max (F x).1 (G x).1) ∧
      ∀ y, (H.symm y).1 = min (F.symm y).1 (G.symm y).1 := by
  let A (p : ℝ × V) := (max (F p).1 (G p).1,p.2)
  let B (p : ℝ × V) := (min (F.symm p).1 (G.symm p).1,p.2)
  have leq (x y : ℝ × V) (e : x.2 = y.2) : (A x).1 ≤ y.1 ↔ x.1 ≤ (B y).1 := by
    simp only [A,B,max_le_iff,le_min_iff,f.le x y e,g.le x y e]
  have ltq (x y : ℝ × V) (e : x.2 = y.2) : (A x).1 < y.1 ↔ x.1 < (B y).1 := by
    simp only [A,B,max_lt_iff,lt_min_iff,f.lt_inv x y e,g.lt_inv x y e]
  have left : Function.LeftInverse B A := by
    intro x
    exact Prod.ext (le_antisymm (le_of_not_gt fun bad =>
      lt_irrefl _ ((ltq x (A x) rfl).mpr bad)) ((leq x (A x) rfl).mp le_rfl)) rfl
  have right : Function.RightInverse B A := by
    intro x
    exact Prod.ext (le_antisymm ((leq (B x) x rfl).mpr le_rfl)
      (le_of_not_gt fun bad => lt_irrefl _ ((ltq (B x) x rfl).mp bad))) rfl
  have ca : Continuous A :=
    (F.continuous.fst.max G.continuous.fst).prodMk continuous_snd
  have cb : Continuous B :=
    (F.symm.continuous.fst.min G.symm.continuous.fst).prodMk continuous_snd
  have pa : Pieces A := pf.1.choose pg.1 (fun x => by
    rcases max_choice (F x).1 (G x).1 with h|h
    · exact Or.inl (Prod.ext h (f.base x).symm)
    exact Or.inr (Prod.ext h (g.base x).symm))
  have pb : Pieces B := pf.2.choose pg.2 (fun x => by
    rcases min_choice (F.symm x).1 (G.symm x).1 with h|h
    · exact Or.inl (Prod.ext h (f.symm.base x).symm)
    exact Or.inr (Prod.ext h (g.symm.base x).symm))
  refine ⟨⟨⟨A,B,left,right⟩,ca,cb⟩,⟨fun _ => rfl,?_⟩,⟨pa,pb⟩,fun _ => rfl,fun _ => rfl⟩
  intro x y e h
  exact max_lt_iff.mpr ⟨(f.lt x y e h).trans_le (le_max_left _ _),
    (g.lt x y e h).trans_le (le_max_right _ _)⟩

end Rising
end
end Tame.PL
end

/-! ## Intrexagon.AffineRise -/
section

/-!
# Interpolation at two points by an affine change of height

For distinct base points use a continuous linear form separating them.
At a common base point the given order permits a positive slope.
-/
namespace Tame.PL.Rising
open Set Function
noncomputable section
variable {V : Type*} [NormedAddCommGroup V]

section
variable (a b : V → ℝ) (ca : Continuous a) (cb : Continuous b) (pos : ∀ u, 0 < a u)

/-- Change heights in a continuous family of vertical lines, with positive slopes. -/
def fiberChange : (ℝ × V) ≃ₜ (ℝ × V) where
  toFun x := (a x.2 * x.1 + b x.2, x.2)
  invFun x := ((a x.2)⁻¹ * (x.1 - b x.2), x.2)
  left_inv x := by simp [inv_mul_cancel_left₀ (pos _).ne']
  right_inv x := by simp [mul_inv_cancel_left₀ (pos _).ne']
  continuous_toFun := (((ca.comp continuous_snd).mul continuous_fst).add
    (cb.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (((ca.comp continuous_snd).inv₀ (fun p => (pos _).ne')).mul
    (continuous_fst.sub (cb.comp continuous_snd))).prodMk continuous_snd

theorem rising_fiberChange : Rising (fiberChange a b ca cb pos) := by
  refine ⟨fun _ => rfl,?_⟩
  intro x y eq lt
  change a x.2 * x.1 + b x.2 < a y.2 * y.1 + b y.2
  rw [eq]
  exact add_lt_add_left (mul_lt_mul_of_pos_left lt (pos _)) _

end

variable [NormedSpace ℝ V]

theorem fit (a b : ℝ) (ha : 0 < a) (l : V →L[ℝ] ℝ) :
    ∃ F : (ℝ × V) ≃ₜ (ℝ × V), Rising F ∧ Both F ∧
      ∀ x, (F x).1 = a*x.1 + l x.2 + b := by
  have f := rising_fiberChange (fun _ => a) (fun v => l v + b)
    continuous_const (l.continuous.add continuous_const) (fun _ => ha)
  let z := (LinearMap.fst ℝ ℝ V).toAffineMap
  let u := (LinearMap.snd ℝ ℝ V).toAffineMap
  let w := l.toLinearMap.toAffineMap.comp u
  let c := AffineMap.const ℝ (ℝ × V) b
  exact ⟨_,f,⟨Pieces.single ((a • z + (w + c)).prod u),
    Pieces.single ((a⁻¹ • (z - (w + c))).prod u)⟩,fun _ => (add_assoc _ _ _).symm⟩

theorem interpolate {H : (ℝ × V) ≃ₜ (ℝ × V)} (h : Rising H) (x y : ℝ × V) :
    ∃ F : (ℝ × V) ≃ₜ (ℝ × V), Rising F ∧ Both F ∧ F x = H x ∧ F y = H y := by
  suffices ∃ (a : ℝ) (l : V →L[ℝ] ℝ), 0 < a ∧
      a * (x.1-y.1) + l (x.2-y.2) = (H x).1 - (H y).1 by
    obtain ⟨a,l,pos,eq⟩ := this
    obtain ⟨F,f,p,e⟩ := fit a ((H y).1-a*y.1-l y.2) pos l
    rw [map_sub,mul_sub] at eq
    exact ⟨F,f,p,Prod.ext (by rw [e]; linarith) ((f.base x).trans (h.base x).symm),
      Prod.ext (by rw [e]; linarith) ((f.base y).trans (h.base y).symm)⟩
  by_cases same : x.2 = y.2
  · rcases lt_trichotomy x.1 y.1 with e|e|e
    · refine ⟨((H x).1-(H y).1)/(x.1-y.1),0,div_pos_of_neg_of_neg
        (sub_neg.mpr (h.lt x y same e)) (sub_neg.mpr e),?_⟩
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr e.ne), map_sub, same, sub_self,add_zero]
    · have eq : x = y := Prod.ext e same
      exact ⟨1,0,zero_lt_one,by simp [eq]⟩
    · refine ⟨((H x).1-(H y).1)/(x.1-y.1),0,
        div_pos (sub_pos.mpr (h.lt y x same.symm e)) (sub_pos.mpr e),?_⟩
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr e.ne'), map_sub, same, sub_self,add_zero]
  obtain ⟨L,w⟩ := SeparatingDual.exists_eq_one (R := ℝ) (sub_ne_zero.mpr same)
  refine ⟨1,((H x).1 - (H y).1 - (x.1-y.1)) • L,one_pos,?_⟩
  rw [smul_apply,w,smul_eq_mul,mul_one,one_mul,add_sub_cancel]

end
end Tame.PL.Rising
end

/-! ## Intrexagon.LatticeApprox -/
section

/-!
# Approximation from interpolation at pairs

This uses two compact inductions. The interpolation property is required
only for the target being approximated. In particular, it will apply when
there is a monotonicity constraint on the functions.
-/
namespace Tame.PL
open Filter Set Topology
noncomputable section
variable {X ι : Type*} [TopologicalSpace X] {F : ι → X → ℝ} {r : X → ℝ}

theorem lattice {K : Set X} (k : IsCompact K) (x₀ : X)
    (c : ∀ i, Continuous (F i)) (d : Continuous r)
    (upper : ∀ i j, ∃ l, ∀ x, F l x = max (F i x) (F j x))
    (lower : ∀ i j, ∃ l, ∀ x, F l x = min (F i x) (F j x))
    (hit : ∀ x y, ∃ i, F i x = r x ∧ F i y = r y) {ε : ℝ} (pos : 0 < ε) :
    ∃ i, ∀ x ∈ K, |F i x - r x| < ε := by
  have above (x : X) : ∃ i, F i x = r x ∧ ∀ y ∈ K, r y - ε < F i y := by
    refine k.induction_on
      (p := fun S => ∃ i, F i x = r x ∧ ∀ y ∈ S, r y - ε < F i y) ?_ ?_ ?_ ?_
    · obtain ⟨i,h,_⟩ := hit x x
      exact ⟨i,h,fun _ hy => hy.elim⟩
    · rintro _ _ s ⟨i,e,h⟩
      exact ⟨i,e,fun y hy => h y (s hy)⟩
    · rintro _ _ ⟨i,e,h⟩ ⟨j,f,g⟩
      obtain ⟨l,eq⟩ := upper i j
      refine ⟨l,by rw [eq,e,f,max_self],?_⟩
      rintro y (hy|hy)
      · rw [eq]
        exact (h y hy).trans_le (le_max_left _ _)
      rw [eq]
      exact (g y hy).trans_le (le_max_right _ _)
    · intro y _
      obtain ⟨i,e,f⟩ := hit x y
      refine ⟨{z | r z - ε < F i z},?_,i,e,fun _ hz => hz⟩
      apply mem_nhdsWithin_of_mem_nhds
      exact (isOpen_lt (d.sub continuous_const) (c i)).mem_nhds
        (show r y - ε < F i y by rw [f]; exact sub_lt_self _ pos)
  have both : ∃ i, (∀ y ∈ K, r y - ε < F i y) ∧ ∀ x ∈ K, F i x < r x + ε := by
    refine k.induction_on
      (p := fun S => ∃ i, (∀ y ∈ K, r y - ε < F i y) ∧ ∀ x ∈ S, F i x < r x + ε)
      ?_ ?_ ?_ ?_
    · obtain ⟨i,_,h⟩ := above x₀
      exact ⟨i,h,fun _ hx => hx.elim⟩
    · rintro _ _ s ⟨i,h,g⟩
      exact ⟨i,h,fun y hy => g y (s hy)⟩
    · rintro _ _ ⟨i,e,h⟩ ⟨j,f,g⟩
      obtain ⟨l,eq⟩ := lower i j
      refine ⟨l,fun y hy => ?_,?_⟩
      · rw [eq]
        exact lt_min (e y hy) (f y hy)
      rintro x (hx|hx)
      · rw [eq]
        exact (min_le_left _ _).trans_lt (h x hx)
      rw [eq]
      exact (min_le_right _ _).trans_lt (g x hx)
    · intro x _
      obtain ⟨i,e,h⟩ := above x
      refine ⟨{z | F i z < r z + ε},?_,i,h,fun _ hz => hz⟩
      apply mem_nhdsWithin_of_mem_nhds
      exact (isOpen_lt (c i) (d.add continuous_const)).mem_nhds
        (show F i x < r x + ε by rw [e]; exact lt_add_of_pos_right _ pos)
  obtain ⟨i,h,g⟩ := both
  refine ⟨i,fun x hx => abs_lt.mpr ⟨?_,?_⟩⟩
  · rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg]
    exact h x hx
  rw [sub_lt_iff_lt_add,add_comm]
  exact g x hx

end
end Tame.PL
end

/-! ## Intrexagon.FiberApprox -/
section

/-!
# Compact approximation of a monotone family of line homeomorphisms

Encode both directions by recording the forward height on one copy
of the space and the negative inverse height on a second copy.
-/
namespace Tame.PL.Rising
open Set Metric Topology Filter
noncomputable section
variable {V : Type*} [NormedAddCommGroup V]

def profile (H : (ℝ × V) ≃ₜ (ℝ × V)) (x : Bool × ℝ × V) : ℝ :=
  if x.1 then (H x.2).1 else -(H.symm x.2).1

theorem profile_cont (H : (ℝ × V) ≃ₜ (ℝ × V)) : Continuous (profile H) := by
  rw [continuous_prod_of_discrete_left]
  rintro (_|_)
  · exact H.symm.continuous.fst.neg
  exact H.continuous.fst

def source (H : (ℝ × V) ≃ₜ (ℝ × V)) (x : Bool × ℝ × V) :=
  if x.1 then x.2 else H.symm x.2

theorem profile_of_agree {F H : (ℝ × V) ≃ₜ (ℝ × V)} (x : Bool × ℝ × V)
    (e : F (source H x) = H (source H x)) : profile F x = profile H x := by
  rcases x with ⟨b,p⟩
  cases b
  · change F (H.symm p) = H (H.symm p) at e
    rw [H.apply_symm_apply] at e
    change -(F.symm p).1 = -(H.symm p).1
    exact congrArg (fun t => -t.1) (F.symm_apply_eq.mpr e.symm)
  exact congrArg Prod.fst e

variable [NormedSpace ℝ V] {H : (ℝ × V) ≃ₜ (ℝ × V)}

theorem on_compact (h : Rising H) {K : Set (ℝ × V)} (c : IsCompact K)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ F : (ℝ × V) ≃ₜ (ℝ × V), Rising F ∧ Both F ∧ ∀ x ∈ K,
      dist (H x) (F x) < ε ∧ dist (H.symm x) (F.symm x) < ε := by
  let I := {F : (ℝ × V) ≃ₜ (ℝ × V) // Rising F ∧ Both F}
  let val (i : I) := profile i.val
  have up (i j : I) : ∃ k : I, ∀ x, val k x = max (val i x) (val j x) := by
    obtain ⟨G,g,p,a,b⟩ := i.property.1.join j.property.1 i.property.2 j.property.2
    refine ⟨⟨G,g,p⟩,?_⟩
    rintro ⟨(_|_),x⟩
    · change -(G.symm x).1 = max (-(i.val.symm x).1) (-(j.val.symm x).1)
      rw [b]
      rcases le_total (i.val.symm x).1 (j.val.symm x).1 with e|e
      · rw [min_eq_left e,max_eq_left (neg_le_neg e)]
      rw [min_eq_right e,max_eq_right (neg_le_neg e)]
    exact a x
  have down (i j : I) : ∃ k : I, ∀ x, val k x = min (val i x) (val j x) := by
    obtain ⟨G,g,p,a,b⟩ := i.property.1.symm.join j.property.1.symm
      i.property.2.symm j.property.2.symm
    refine ⟨⟨G.symm,g.symm,p.symm⟩,?_⟩
    rintro ⟨(_|_),x⟩
    · change -(G x).1 = min (-(i.val.symm x).1) (-(j.val.symm x).1)
      rw [a]
      rcases le_total (i.val.symm x).1 (j.val.symm x).1 with e|e
      · rw [max_eq_right e,min_eq_right (neg_le_neg e)]
      rw [max_eq_left e,min_eq_left (neg_le_neg e)]
    exact b x
  have hit (x y) : ∃ i, val i x = profile H x ∧ val i y = profile H y := by
    obtain ⟨G,g,p,a,b⟩ := h.interpolate (source H x) (source H y)
    exact ⟨⟨G,g,p⟩,profile_of_agree x a,profile_of_agree y b⟩
  obtain ⟨i,e⟩ := lattice ((isCompact_univ (X := Bool)).prod c) (false,0)
    (fun i : I => profile_cont i.val) (profile_cont H) up down hit pe
  refine ⟨i.val,i.property.1,i.property.2,fun x hx => ?_⟩
  have a : |(i.val x).1 - (H x).1| < ε := e (true,x) ⟨mem_univ _,hx⟩
  have b : |-(i.val.symm x).1 - -(H.symm x).1| < ε := e (false,x) ⟨mem_univ _,hx⟩
  rw [neg_sub_neg] at b
  rw [abs_sub_comm] at a
  rw [Prod.dist_eq,Prod.dist_eq,i.property.1.base,i.property.1.symm.base,
    h.base,h.symm.base,dist_self,Real.dist_eq,Real.dist_eq]
  exact ⟨max_lt a pe,max_lt b pe⟩

end
end Tame.PL.Rising
end

/-! ## Intrexagon.Made -/
section

/-! # Construction rules retaining local agreement in infinite limits

Uniform approximation alone gives no control at an isolated prescribed
intersection. We retain the additional fact that the limit constructions
stabilize on a smaller open subset of every nonempty open set. -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
def Settles (F : ℕ → U ≃ₜ V) (f : U ≃ₜ V) : Prop :=
  ∀ D : Set U, IsOpen D → D.Nonempty → ∃ E ⊆ D, IsOpen E ∧ E.Nonempty ∧
    ∀ᶠ n in atTop, EqOn (F n) f E

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem Settles.symm (s : Settles F f) : Settles (fun n => (F n).symm) f.symm := by
  intro D o m
  obtain ⟨E,h,p,b,t⟩ := s _ (o.preimage f.continuous) (m.preimage f.surjective)
  refine ⟨f '' E,image_subset_iff.mpr h,f.isOpenMap _ p,b.image _,?_⟩
  filter_upwards [t] with n a
  rintro _ ⟨y,r,rfl⟩
  rw [Homeomorph.symm_apply_apply]
  exact (F n).symm_apply_eq.mpr (a r).symm

inductive Made : {X Y : Type u} → [NormedAddCommGroup X] → [NormedSpace ℝ X] →
    [NormedAddCommGroup Y] → [NormedSpace ℝ Y] → (X ≃ₜ Y) → Prop where
  | flat {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : X ≃ₜ Y} (p : Both h) : Made h
  | line {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
      {h : (ℝ × X) ≃ₜ (ℝ × X)} (p : Rising h) : Made h
  | symm {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : X ≃ₜ Y} (p : Made h) : Made h.symm
  | trans {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [ProperSpace Y] {h : X ≃ₜ Y} {k : Y ≃ₜ Z}
      (p : Made h) (q : Made k) : Made (h.trans k)
  | limit {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : X ≃ₜ Y} {H : ℕ → X ≃ₜ Y}
      (p : ∀ n, Made (H n)) (t : Tendsto (fun n => pair (H n)) atTop (𝓝 (pair h)))
      (s : Settles H h) : Made h

theorem Both.made (p : Both f) : Made f := Made.flat p

theorem Rising.made [ProperSpace V] {H : (ℝ × V) ≃ₜ (ℝ × V)} (h : Rising H) :
    Made H := Made.line h

theorem made_refl (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] :
    Made (Homeomorph.refl U) := (linear (ContinuousLinearEquiv.refl ℝ U)).made

theorem Made.uniform (h : ∀ n, Made (F n)) (s : Settles F f)
    (a : TendstoUniformly (fun n => F n) f atTop)
    (b : TendstoUniformly (fun n => (F n).symm) f.symm atTop) : Made f := by
  have t : Tendsto (fun n => (pair (F n)).1) atTop (𝓝 (pair f).1) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      fun _ _ => a.tendstoUniformlyOn
  have u : Tendsto (fun n => (pair (F n)).2) atTop (𝓝 (pair f).2) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      fun _ _ => b.tendstoUniformlyOn
  exact Made.limit h (t.prodMk_nhds u) s

end
end Tame.PL
end

/-! ## Intrexagon.MadeLift -/
section

/-! # Keeping an extra coordinate fixed preserves the construction rules -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}

def carry (f : U ≃ₜ V) := (Homeomorph.refl ℝ).prodCongr f

theorem Pieces.carry {h : U → V} (a : Pieces h) :
    Pieces (fun x : ℝ × U => (x.1,h x.2)) := by
  intro K k
  obtain ⟨s,fin,g⟩ := a _ (k.image continuous_snd)
  let b (v : U →ᵃ[ℝ] V) := (AffineMap.id ℝ ℝ).prodMap v
  refine ⟨b '' s,fin.image _,?_⟩
  intro x m
  obtain ⟨a,p,e⟩ := g _ ⟨x,m,rfl⟩
  exact ⟨_,⟨a,p,rfl⟩,Prod.ext rfl e⟩

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem Settles.carry (s : Settles F f) : Settles (fun n => PL.carry (F n)) (PL.carry f) := by
  intro D o m
  obtain ⟨E,i,p,⟨y,r⟩,t⟩ := s _ (isOpenMap_snd D o) (m.image _)
  obtain ⟨x,d,e⟩ := i r
  refine ⟨D ∩ Prod.snd ⁻¹' E,inter_subset_left,o.inter (p.preimage continuous_snd),
    ⟨x,d,show x.2 ∈ E by rwa [e]⟩,?_⟩
  exact t.mono fun n h _ b => Prod.ext rfl (h b.2)

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem carry_conv [ProperSpace U] [ProperSpace V]
    (s : Tendsto (fun n => pair (F n)) atTop (𝓝 (pair f))) :
    Tendsto (fun n => pair (carry (F n))) atTop (𝓝 (pair (carry f))) := by
  let addU (a : C(U,V)) : C(ℝ × U,ℝ × V) :=
    ContinuousMap.fst.prodMk (a.comp ContinuousMap.snd)
  let addV (a : C(V,U)) : C(ℝ × V,ℝ × U) :=
    ContinuousMap.fst.prodMk (a.comp ContinuousMap.snd)
  have c : Continuous addU := ContinuousMap.continuous_prodMk.comp
    (continuous_const.prodMk (continuous_id.compCM continuous_const))
  have d : Continuous addV := ContinuousMap.continuous_prodMk.comp
    (continuous_const.prodMk (continuous_id.compCM continuous_const))
  exact ((c.prodMap d).tendsto _).comp s

theorem line_carry [ProperSpace V] {h : (ℝ × V) ≃ₜ (ℝ × V)}
    (p : Rising h) : Made (carry h) := by
  let a : (ℝ × ℝ × V) →ₗ[ℝ] (ℝ × ℝ × V) :=
    ⟨⟨fun x => (x.2.1,x.1,x.2.2),fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have c : Continuous a := (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  let r : (ℝ × ℝ × V) ≃ₜ (ℝ × ℝ × V) := ⟨⟨a,a,fun _ => rfl,fun _ => rfl⟩,c,c⟩
  have g : Both r := ⟨Pieces.single a.toAffineMap,Pieces.single a.toAffineMap⟩
  have b : Rising ((r.trans (carry h)).trans r) := by
    refine ⟨fun x => Prod.ext rfl (p.base (x.1,x.2.2)),?_⟩
    intro x y e l
    exact p.lt (x.1,x.2.2) (y.1,y.2.2) (show x.2.2 = y.2.2 from congrArg (@Prod.snd ℝ V) e) l
  exact g.made.trans (b.made.trans g.made)

theorem Made.carry (h : Made f) : ∀ [ProperSpace U] [ProperSpace V], Made (PL.carry f) := by
  induction h with
  | flat p => intros; exact Made.flat ⟨p.1.carry,p.2.carry⟩
  | line p => intros; exact line_carry p
  | symm _ ih => intros; exact Made.symm ih
  | trans _ _ ih ig => intros; exact Made.trans ih ig
  | limit _ t s ih => intros; exact Made.limit (fun n => ih n) (carry_conv t) s.carry

end
end Tame.PL
end

/-! ## Intrexagon.Turn -/
section

/-!
# Transverse coordinates for a curve of winding one

Work in the cover of a product of a circle and a square. A path
avoiding the closed test set S will give a complex-valued factor.
This file treats multiplication under concatenation and cancellation
of the jumps when the endpoints differ by one turn.
-/

namespace Tame.Turn
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section
open scoped Classical

abbrev Z := ℝ × ℝ
abbrev Strip := ℝ × Z

def wrap : Strip → Domain := Prod.map modOne id

theorem wrap_cont : Continuous wrap := modOne_cont.prodMap continuous_id

theorem wrap_open : IsOpenMap wrap :=
  (show IsOpenMap modOne from
    (AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap).prodMap (show IsOpenMap (id : Z → Z) from fun s hs => by simpa using hs)

theorem wrap_onto : Surjective wrap := by
  rintro ⟨x,z⟩
  obtain ⟨y,e⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨(y,z),Prod.ext e rfl⟩

def project : Z ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

/-- The only zero in the closed square is b. On the rim this
is the unmodified complex coordinate. -/
def factor (b z : Z) : ℂ :=
  project (z - ((1 - ‖z‖) / (1 - ‖b‖)) • b)

theorem factor_ne {b z : Z} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) (diff : z ≠ b) :
    factor b z ≠ 0 := by
  intro h
  have e : z = ((1 - ‖z‖) / (1 - ‖b‖)) • b :=
    sub_eq_zero.mp (project.map_eq_zero_iff.mp h)
  have c := congrArg norm e
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
    div_mul_eq_mul_div] at c
  have a := (eq_div_iff (show 1 - ‖b‖ ≠ 0 by linarith)).mp c
  have eq : ‖z‖ = ‖b‖ := by nlinarith
  rw [eq,div_self (show 1 - ‖b‖ ≠ 0 by linarith),one_smul] at e
  exact diff e

theorem factor_edge {b z : Z} (hz : ‖z‖ = 1) : factor b z = project z := by
  simp [factor,hz]

theorem factor_cont {X : Type*} [TopologicalSpace X] {b z : X → Z} {x : X}
    (cb : ContinuousAt b x) (cz : ContinuousAt z x) (hb : ‖b x‖ < 1) :
    ContinuousAt (fun y => factor (b y) (z y)) x :=
  project.continuous.continuousAt.comp
    (cz.sub (((continuousAt_const.sub cz.norm).div
      (continuousAt_const.sub cb.norm) (sub_ne_zero.mpr hb.ne')).smul cb))

def safe (S : Set Domain) : Set Strip :=
  {p | ‖p.2‖ < 1 ∧ wrap p ∉ S}

theorem safe_open {S : Set Domain} (hS : IsClosed S) : IsOpen (safe S) :=
  (isOpen_lt continuous_snd.norm continuous_const).inter (hS.preimage wrap_cont).isOpen_compl

def pitch (p y : Strip) : ℤ := ⌊y.1 - p.1⌋

def jump (p y : Strip) : ℂ :=
  if modOne p.1 = modOne y.1 then factor p.2 y.2 else 1

variable {S : Set Domain} {p q r y : Strip}

theorem jump_ne (s : S ⊆ Tube) (hp : p ∈ safe S) (hy : wrap y ∈ S) :
    jump p y ≠ 0 := by
  unfold jump
  split
  next eq =>
    apply factor_ne hp.1 (s hy)
    intro e
    exact hp.2 ((show wrap p = wrap y from Prod.ext eq e.symm).symm ▸ hy)
  exact one_ne_zero

def fromRight (y : Strip) := 𝓝[{v : Strip | y.1 ≤ v.1}] y
def fromLeft (y : Strip) := 𝓝[{v : Strip | v.1 < y.1}] y

structure Leg (S : Set Domain) (p q : Strip) (f : Strip → ℂ) : Prop where
  start : p ∈ safe S
  finish : q ∈ safe S
  periodic : ∀ (y : Strip) (m : ℤ), f (y.1 + m, y.2) = f y
  nonzero : ∀ y, wrap y ∈ S → f y ≠ 0
  edge : ∀ y, wrap y ∈ S → ‖y.2‖ = 1 → f y = project y.2 ^ (pitch p y - pitch q y)
  right : ∀ y, wrap y ∈ S → Tendsto f (fromRight y) (𝓝 (f y))
  left : ∀ y, wrap y ∈ S → Tendsto f (fromLeft y) (𝓝 (f y * jump q y / jump p y))

def Linked (S : Set Domain) (p q : Strip) := ∃ f, Leg S p q f

theorem Linked.join (s : S ⊆ Tube) (a : Linked S p q) (b : Linked S q r) :
    Linked S p r := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨fun y => f y * g y,h.start,k.finish,?_,?_,?_,?_,?_⟩
  · intro y m
    rw [h.periodic,k.periodic]
  · intro y hy
    exact mul_ne_zero (h.nonzero y hy) (k.nonzero y hy)
  · intro y hy e
    have ne : project y.2 ≠ 0 := project.map_ne_zero_iff.mpr (norm_pos_iff.mp (by linarith))
    rw [h.edge y hy e,k.edge y hy e,← zpow_add₀ ne,sub_add_sub_cancel]
  · intro y hy
    exact (h.right y hy).mul (k.right y hy)
  · intro y hy
    have c := (h.left y hy).mul (k.left y hy)
    have nz := jump_ne s h.finish hy
    have np := jump_ne s h.start hy
    rw [show f y * g y * jump r y / jump p y =
        f y * jump q y / jump p y * (g y * jump r y / jump q y) by field_simp]
    exact c

theorem Linked.refl (s : S ⊆ Tube) (hp : p ∈ safe S) : Linked S p p := by
  refine ⟨fun _ => 1,hp,hp,fun _ _ => rfl,fun _ _ => one_ne_zero,?_,?_,?_⟩
  · intro y _ _
    simp
  · exact fun _ _ => tendsto_const_nhds
  · intro y hy
    rw [one_mul,div_self (jump_ne s hp hy)]
    exact tendsto_const_nhds

theorem Leg.closed_continuous {f : Strip → ℂ} (h : Leg S p q f)
    (s : S ⊆ Tube) (loop : wrap p = wrap q) (hy : wrap y ∈ S) : ContinuousAt f y := by
  have eq : jump q y = jump p y := by
    have m : modOne q.1 = modOne p.1 := congrArg Prod.fst loop.symm
    have n : q.2 = p.2 := congrArg (fun a : Domain => a.2) loop.symm
    rw [jump,jump,m,n]
  have a := h.left y hy
  rw [eq,mul_div_cancel_right₀ _ (jump_ne s h.start hy)] at a
  have l : ContinuousWithinAt f {v : Strip | v.1 < y.1} y := a
  have r : ContinuousWithinAt f {v : Strip | y.1 ≤ v.1} y := h.right y hy
  exact (l.union r).continuousAt (mem_of_superset univ_mem (fun v _ => lt_or_ge v.1 y.1))

end
end Tame.Turn
end

/-! ## Intrexagon.MadeStrip -/
section

/-! # Every open patch has a point off a specified column -/
namespace Tame.Stack
open Set Topology Metric Filter Turn
noncomputable section

theorem off_column {D : Set Strip} (o : IsOpen D) (m : D.Nonempty) (u : Z) :
    ∃ x ∈ D, x.2 ≠ u := by
  have a := isOpenMap_snd D o
  obtain ⟨x,d⟩ := m
  by_cases e : x.2 = u
  · have v : Prod.snd '' D ∈ 𝓝[≠] u :=
      mem_nhdsWithin_of_mem_nhds (a.mem_nhds ⟨x,d,e⟩)
    obtain ⟨_,⟨y,b,rfl⟩,p⟩ := ((eventually_mem_set.mpr v).and
      (eventually_mem_nhdsWithin (s:={u}ᶜ) (a:=u))).exists
    exact ⟨y,b,p⟩
  exact ⟨x,d,e⟩

end
end Tame.Stack
end

/-! ## Intrexagon.ConvergingMoves -/
section

/-!
# Choosing successively smaller ambient motions

We use the compact-open topology simultaneously on the maps and their
inverses. Every finite stage may impose its own conditions on the next
step, provided a correction of arbitrarily small displacement exists.
-/
namespace Tame.PL
open Filter Topology Set Metric
noncomputable section

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [LocallyCompactSpace U] [SigmaCompactSpace U] [CompleteSpace U]

omit [NormedSpace ℝ U] [SigmaCompactSpace U] [CompleteSpace U] in
theorem close_pairs {M : U ≃ₜ U} (G : ℕ → U ≃ₜ U) {d : ℕ → ℝ}
    (t : Tendsto d atTop (𝓝 0)) (h : ∀ n x, dist (G n x) x < d n) :
    Tendsto (fun n => pair (M.trans (G n))) atTop (𝓝 (pair M)) := by
  have g : TendstoUniformly (fun n x => G n x) id atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε e
    filter_upwards [t.eventually (gt_mem_nhds e)] with n u x
    rw [dist_comm]
    exact (h _ _).trans u
  have j : TendstoUniformly (fun n x => (G n).symm x) id atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε e
    filter_upwards [t.eventually (gt_mem_nhds e)] with n u x
    simpa only [Homeomorph.apply_symm_apply,id_eq] using (h n ((G n).symm x)).trans u
  have a : Tendsto (fun n => (pair (G n)).1) atTop (𝓝 (ContinuousMap.id U)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ _ =>
      g.tendstoUniformlyOn
  have b : Tendsto (fun n => (pair (G n)).2) atTop (𝓝 (ContinuousMap.id U)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ _ =>
      j.tendstoUniformlyOn
  exact (a.compCM (tendsto_const_nhds (x := (pair M).1))).prodMk_nhds
    ((tendsto_const_nhds (x := (pair M).2)).compCM b)

omit [NormedSpace ℝ U] [SigmaCompactSpace U] [CompleteSpace U] in
theorem pair_limit {F : ℕ → U ≃ₜ U} {p : C(U,U) × C(U,U)}
    (t : Tendsto (fun n => pair (F n)) atTop (𝓝 p)) :
    ∃ M : U ≃ₜ U, pair M = p := by
  have a : p.2.comp p.1 = ContinuousMap.id U := by
    apply tendsto_nhds_unique (t.snd_nhds.compCM t.fst_nhds)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    ext x
    exact ((F n).symm_apply_apply x).symm
  have b : p.1.comp p.2 = ContinuousMap.id U := by
    apply tendsto_nhds_unique (t.fst_nhds.compCM t.snd_nhds)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    ext x
    exact ((F n).apply_symm_apply x).symm
  exact ⟨⟨⟨p.1,p.2,fun x => DFunLike.congr_fun a x,fun x => DFunLike.congr_fun b x⟩,
    p.1.continuous,p.2.continuous⟩,rfl⟩

/-- A complete metric for the pair space allows the size of every move
to depend on all earlier choices. -/
theorem convergent_moves (V : ℕ → (U ≃ₜ U) → Prop)
    (R : ℕ → (U ≃ₜ U) → (U ≃ₜ U) → Prop)
    {A : U ≃ₜ U} (start : V 0 A)
    (step : ∀ n M, V n M → ∀ ε : ℝ, 0 < ε →
      ∃ N : U ≃ₜ U, (∀ x, dist (N x) x < ε) ∧ V (n+1) (M.trans N) ∧ R n M (M.trans N)) :
    ∃ (F : ℕ → U ≃ₜ U) (M : U ≃ₜ U), F 0 = A ∧ (∀ n, V n (F n)) ∧
      (∀ n, R n (F n) (F (n+1))) ∧ Tendsto (fun n => pair (F n)) atTop (𝓝 (pair M)) := by
  let := UniformSpace.metricSpace (C(U,U) × C(U,U))
  have next (n : ℕ) (M : {M // V n M}) :
      ∃ B : {B // V (n+1) B}, R n M.val B.val ∧
        dist (pair M.val) (pair B.val) ≤ 1 * (1/2:ℝ)^n := by
    obtain ⟨d,_,pos,t⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    choose G s g r using fun i => step n _ M.property _ (pos i)
    have a := close_pairs (M := M.val) G t s
    have hp : 0 < 1 * (1/2:ℝ)^n := by positivity
    obtain ⟨i,hi⟩ := (a.eventually (ball_mem_nhds _ hp)).exists
    exact ⟨⟨_,g i⟩,r i,by rw [dist_comm]; exact (mem_ball.mp hi).le⟩
  choose B r d using next
  let F : ∀ n, {M // V n M} := Nat.rec ⟨A,start⟩ B
  have c : CauchySeq (fun n => pair (F n).val) :=
    cauchySeq_of_le_geometric (1/2) 1 (by norm_num) fun n => d n (F n)
  obtain ⟨q,tq⟩ := cauchySeq_tendsto_of_complete c
  obtain ⟨M,e⟩ := pair_limit tq
  exact ⟨fun n => (F n).val,M,rfl,fun n => (F n).property,fun n => r n (F n),by rw [e]; exact tq⟩

omit [NormedSpace ℝ U] [LocallyCompactSpace U] [SigmaCompactSpace U] [CompleteSpace U] in
theorem eval_limit {F : ℕ → U ≃ₜ U} {M : U ≃ₜ U}
    (t : Tendsto (fun n => pair (F n)) atTop (𝓝 (pair M))) (x : U) :
    Tendsto (fun n => F n x) atTop (𝓝 (M x)) :=
  (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp t.fst_nhds
    {x} (isCompact_singleton)).tendsto_at (mem_singleton x)

end
end Tame.PL
end

/-! ## Intrexagon.TurnFloor -/
section

/-!
# Signed intersections of one short lifted edge with a meridian
-/
namespace Tame.Turn
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section
open scoped Classical

variable {p q y : Strip}

theorem lift_unique {a b : ℝ} (h : modOne a = modOne b) :
    ∃ m : ℤ, b = a + m := by
  have eq : modOne (b-a) = 0 := by
    rw [← add_left_inj (modOne a),← modOne_add,sub_add_cancel,h,zero_add]
  obtain ⟨m,em⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp eq
  simp only [zsmul_eq_mul,mul_one] at em
  exact ⟨m,(sub_eq_iff_eq_add'.mp em.symm)⟩

def hit (p y : Strip) : ℤ := if modOne p.1 = modOne y.1 then 1 else 0

theorem pitch_right (p y : Strip) :
    ∀ᶠ v in fromRight y, pitch p v = pitch p y := by
  apply tendsto_pure.mp
  apply (tendsto_floor_right_pure_floor (y.1-p.1)).comp
    (f := fun v : Strip => v.1-p.1)
  exact ContinuousAt.continuousWithinAt ((continuous_fst.sub continuous_const).continuousAt)
    |>.tendsto_nhdsWithin (fun v h => sub_le_sub_right (show y.1 ≤ v.1 from h) p.1)

theorem pitch_left (p y : Strip) :
    ∀ᶠ v in fromLeft y, pitch p v = pitch p y - hit p y := by
  have h : pitch p y - hit p y = ⌈y.1-p.1⌉ - 1 := by
    unfold pitch hit
    split
    next e =>
      obtain ⟨m,eq⟩ := lift_unique e
      rw [eq,add_sub_cancel_left,Int.floor_intCast,Int.ceil_intCast]
    next n =>
      rw [sub_zero]
      have ne : ⌊y.1-p.1⌋ ≠ ⌈y.1-p.1⌉ := by
        intro e
        have eq := le_antisymm (Int.floor_le _) (e.symm ▸ Int.le_ceil (y.1-p.1))
        exact n (by rw [sub_eq_iff_eq_add'.mp eq.symm,modOne_add,modOne_integer,add_zero])
      exact eq_sub_of_add_eq (le_antisymm ((Int.floor_le_ceil _).lt_of_ne ne)
        (Int.ceil_le_floor_add_one _))
  rw [h]
  apply tendsto_pure.mp
  apply (tendsto_floor_left_pure_ceil_sub_one (y.1-p.1)).comp
    (f := fun v : Strip => v.1-p.1)
  exact ContinuousAt.continuousWithinAt ((continuous_fst.sub continuous_const).continuousAt)
    |>.tendsto_nhdsWithin (fun v h => sub_lt_sub_right (show v.1 < y.1 from h) p.1)

def sweeps (p q y : Strip) : Prop :=
  ∃ u ∈ Icc (0:ℝ) 1, modOne (p.1 + u * (q.1-p.1)) = modOne y.1

theorem sweeps.start (h : modOne p.1 = modOne y.1) : sweeps p q y :=
  ⟨0,⟨le_rfl,zero_le_one⟩,by simpa using h⟩

theorem sweeps.finish (h : modOne q.1 = modOne y.1) : sweeps p q y :=
  ⟨1,⟨zero_le_one,le_rfl⟩,by simpa using h⟩

theorem sweeps.of_ne (h : pitch p y ≠ pitch q y) : sweeps p q y := by
  let f (u : ℝ) := y.1 - (p.1 + u * (q.1-p.1))
  have zero : f 0 = y.1-p.1 := by simp [f]
  have one : f 1 = y.1-q.1 := by simp [f]
  have step {a b : ℝ} (l : ⌊a⌋ < ⌊b⌋) : (⌊b⌋:ℝ) ∈ uIcc a b :=
    mem_uIcc_of_le (Int.floor_lt.mp l).le (Int.floor_le _)
  have mid : ∃ n : ℤ, (n:ℝ) ∈ uIcc (f 0) (f 1) := by
    rw [zero,one]
    rcases h.lt_or_gt with l|l
    · exact ⟨_, step l⟩
    rw [uIcc_comm]
    exact ⟨_, step l⟩
  obtain ⟨n,hn⟩ := mid
  obtain ⟨u,hu,e⟩ := intermediate_value_uIcc (a:=0) (b:=1) (show Continuous f by
    unfold f; fun_prop).continuousOn hn
  rw [uIcc_of_le zero_le_one] at hu
  refine ⟨u,hu,?_⟩
  unfold f at e
  exact (show modOne _ = modOne y.1 by
    rw [sub_eq_iff_eq_add'.mp e,modOne_add _ (n:ℝ),modOne_integer,add_zero])

def phase (p q y : Strip) : ℝ :=
  (AddCircle.equivIco (1:ℝ) (-(1/2)) (modOne y.1 - modOne p.1)).val / (q.1-p.1)

theorem phase_local (short : |q.1-p.1| < 1/2) (sep : q.1 ≠ p.1)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (e : modOne (p.1 + u * (q.1-p.1)) = modOne y.1) :
    phase p q y = u ∧ ContinuousAt (phase p q) y := by
  have h : |u * (q.1-p.1)| < 1/2 := by
    rw [abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt short
  have m : u * (q.1-p.1) ∈ Ioo (-(1/2):ℝ) (-(1/2)+1) := by
    rw [neg_add_eq_sub,sub_half]
    exact abs_lt.mp h
  have f : modOne y.1 - modOne p.1 = modOne (u*(q.1-p.1)) := by
    rw [← e,modOne_add,add_sub_cancel_left]
  constructor
  · rw [phase,f,modOne,AddCircle.equivIco_coe_eq (Ioo_subset_Ico_self m)]
    exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr sep)
  have n : modOne y.1 - modOne p.1 ≠ modOne (-(1/2)) := by
    rw [f]
    exact fun w => m.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ))
      (Ioo_subset_Ico_self m) (left_mem_Ico.mpr (lt_add_of_pos_right _ zero_lt_one))).mp w)
  have c : Continuous (fun v : Strip => modOne v.1 - modOne p.1) :=
    (modOne_cont.comp continuous_fst).sub continuous_const
  have z := (AddCircle.continuousAt_equivIco _ _ n).comp (f := fun v : Strip =>
    modOne v.1 - modOne p.1) (c.continuousAt (x := y))
  exact (continuous_subtype_val.continuousAt.comp z).div_const _

end
end Tame.Turn
end

/-! ## Intrexagon.TurnFactor -/
section

/-!
# A local contribution to the transverse coordinate
-/
namespace Tame.Turn
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section
open scoped Classical

variable {S : Set Domain} {p q y : Strip}

def cross (p q y : Strip) : Z := p.2 + phase p q y • (q.2 - p.2)

def base (p q y : Strip) : ℂ := factor (cross p q y) y.2

def contribution (p q y : Strip) : ℂ := base p q y ^ (pitch p y - pitch q y)

theorem contribution_periodic (p q y : Strip) (m : ℤ) :
    contribution p q (y.1+m,y.2) = contribution p q y := by
  simp only [contribution,base,cross,phase,pitch,add_sub_right_comm y.1 (m:ℝ),
    modOne_add,modOne_integer,add_zero,Int.floor_add_intCast,add_sub_add_right_eq_sub]

structure Link (S : Set Domain) (p q : Strip) : Prop where
  short : |q.1-p.1| < 1/2
  sep : q.1 ≠ p.1
  clear : ∀ u ∈ Icc (0:ℝ) 1, p + u • (q-p) ∈ safe S

namespace Link
variable (h : Link S p q)
include h

theorem local_base (s : S ⊆ Tube) (hy : wrap y ∈ S) (m : sweeps p q y) :
    ContinuousAt (base p q) y ∧ base p q y ≠ 0 := by
  obtain ⟨u,hu,eu⟩ := m
  obtain ⟨e,c⟩ := phase_local h.short h.sep hu eu
  have a : cross p q y = (p + u • (q-p)).2 := by rw [cross,e]; rfl
  have low : ‖cross p q y‖ < 1 := a.symm ▸ (h.clear u hu).1
  have away : y.2 ≠ cross p q y := by
    intro k
    have eq : wrap (p + u • (q-p)) = wrap y := Prod.ext eu (a.symm.trans k.symm)
    exact (h.clear u hu).2 (eq.symm ▸ hy)
  have c' : ContinuousAt (cross p q) y := continuousAt_const.add (c.smul continuousAt_const)
  exact ⟨factor_cont c' continuousAt_snd low,factor_ne low (s hy) away⟩

theorem source : base p q y ^ hit p y = jump p y := by
  unfold hit jump
  split
  next ep =>
    have a := (phase_local (y := y) h.short h.sep
      (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) (by simpa using ep)).1
    simp [base,cross,a]
  simp

theorem target : base p q y ^ hit q y = jump q y := by
  unfold hit jump
  split
  next eq =>
    have a := (phase_local (y := y) h.short h.sep
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) (by simpa using eq)).1
    simp [base,cross,a]
  simp

theorem left (s : S ⊆ Tube) (hy : wrap y ∈ S) :
    Tendsto (contribution p q) (fromLeft y)
      (𝓝 (contribution p q y * jump q y / jump p y)) := by
  have e := (pitch_left p y).and (pitch_left q y)
  by_cases m : sweeps p q y
  · obtain ⟨c,ne⟩ := h.local_base s hy m
    let n := pitch p y - pitch q y + hit q y - hit p y
    have a := (c.zpow₀ n (Or.inl ne)).tendsto
    have b : base p q y ^ n = contribution p q y * jump q y / jump p y := by
      rw [contribution,← h.source,← h.target]
      unfold n
      rw [zpow_sub₀ ne,zpow_add₀ ne]
    rw [← b]
    apply (tendsto_nhdsWithin_of_tendsto_nhds a).congr'
    filter_upwards [e] with v ev
    rw [contribution,ev.1,ev.2]
    exact congrArg (fun j : ℤ => base p q v ^ j) (by unfold n; ring)
  · have np : modOne p.1 ≠ modOne y.1 := fun e => m (.start e)
    have nq : modOne q.1 ≠ modOne y.1 := fun e => m (.finish e)
    have same : pitch p y = pitch q y := by_contra fun n => m (.of_ne n)
    rw [jump,jump,ite_eq_right np,ite_eq_right nq,contribution,same,sub_self,zpow_zero,mul_one,div_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [e] with v ev
    simp [contribution,ev.1,ev.2,hit,np,nq,same]

theorem linked (s : S ⊆ Tube) : Linked S p q := by
  have a : p ∈ safe S := by simpa using h.clear 0 ⟨le_rfl,zero_le_one⟩
  have b : q ∈ safe S := by simpa using h.clear 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨contribution p q,a,b,contribution_periodic _ _,?_,?_,?_,fun y => h.left s⟩
  · intro y hy
    by_cases e : pitch p y = pitch q y
    · simp [contribution,e]
    exact zpow_ne_zero _ (h.local_base s hy (.of_ne e)).2
  · intro y _ edge
    simp only [contribution,base,factor_edge edge]
  · intro y hy
    have e := (pitch_right p y).and (pitch_right q y)
    by_cases same : pitch p y = pitch q y
    · rw [contribution,same,sub_self,zpow_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [e] with v ev
      simp [contribution,ev.1,ev.2,same]
    · obtain ⟨c,ne⟩ := h.local_base s hy (.of_ne same)
      have z := (c.zpow₀ (pitch p y - pitch q y) (Or.inl ne)).tendsto
      apply (tendsto_nhdsWithin_of_tendsto_nhds z).congr'
      filter_upwards [e] with v ev
      simp only [contribution,ev.1,ev.2]

end Link
end
end Tame.Turn
end

/-! ## Intrexagon.TurnPath -/
section

/-!
# Passing from arbitrarily short edges to an arbitrary continuous curve

Only the compact test set is fixed. No fiber count or rectifiability
assumption is made for the path. The points reachable by finitely many
local contributions form a clopen set along the path.
-/
namespace Tame.Turn
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial
noncomputable section

variable {S : Set Domain} {a p q : Strip} {r : ℝ}

theorem linked_in_ball (s : S ⊆ Tube) (small : r ≤ 1/4)
    (ok : ball a r ⊆ safe S) (hp : p ∈ ball a r) (hq : q ∈ ball a r)
    (ne : q.1 ≠ p.1) : Linked S p q := by
  have d : dist q p ≤ dist q a + dist p a := dist_triangle_right q p a
  have e : |q.1-p.1| ≤ dist q p := by
    rw [← Real.dist_eq,Prod.dist_eq]
    exact le_max_left _ _
  have size : |q.1-p.1| < 1/2 := by linarith [mem_ball.mp hp,mem_ball.mp hq]
  apply Link.linked _ s
  exact ⟨size,ne,fun u hu => ok ((convex_ball a r).add_smul_sub_mem hp hq hu)⟩

theorem linked_near (c : IsClosed S) (s : S ⊆ Tube) (ha : a ∈ safe S) :
    ∀ᶠ p in 𝓝 a, Linked S a p ∧ Linked S p a := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (safe_open c) a ha
  let b := min r (1/4)
  have pb : 0 < b := lt_min hr (by norm_num)
  have sb : b ≤ 1/4 := min_le_right _ _
  have sub : ball a b ⊆ safe S := (ball_subset_ball (min_le_left _ _)).trans h
  have a0 : a ∈ ball a b := mem_ball_self pb
  let q : Strip := (a.1+b/2,a.2)
  have hq : q ∈ ball a b := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    change dist (a.1+b/2) a.1 < b ∧ dist a.2 a.2 < b
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos pb),dist_self]
    exact ⟨half_lt_self pb,pb⟩
  have qn : q.1 ≠ a.1 := by dsimp [q]; linarith
  filter_upwards [ball_mem_nhds a pb] with p hp
  by_cases e : p.1 = a.1
  · have qp := show q.1 ≠ p.1 by rw [e]; exact qn
    exact ⟨(linked_in_ball s sb sub a0 hq qn).join s (linked_in_ball s sb sub hq hp qp.symm),
      (linked_in_ball s sb sub hp hq qp).join s (linked_in_ball s sb sub hq a0 qn.symm)⟩
  exact ⟨linked_in_ball s sb sub a0 hp e,linked_in_ball s sb sub hp a0 (Ne.symm e)⟩

theorem linked_connected (c : IsClosed S) (s : S ⊆ Tube)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → Strip}
    (cf : Continuous f) (safe_f : ∀ t, f t ∈ safe S) (x y : X) :
    Linked S (f x) (f y) := by
  let A := {t | Linked S (f x) (f t)}
  have times (t : X) : ∀ᶠ u in 𝓝 t, Linked S (f t) (f u) ∧ Linked S (f u) (f t) :=
    (cf.tendsto t).eventually (linked_near c s (safe_f t))
  have op : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t (ht : Linked S _ _)
    exact (times t).mono (fun _ hu => ht.join s hu.1)
  have co : IsClosed A := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (times t).mono (fun u hu (a : Linked S (f x) (f u)) => ht (a.join s hu.2))
  have all : univ ⊆ A := isPreconnected_univ.subset_isClopen ⟨co,op⟩
    ⟨x,mem_univ _,Linked.refl s (safe_f x)⟩
  exact all (mem_univ y)

theorem descend {f : Strip → ℂ} (h : Leg S p q f) (s : S ⊆ Tube)
    (one : q.1 = p.1 + 1) (same : q.2 = p.2) :
    ∃ g : Domain → ℂ, ContinuousOn g S ∧ (∀ a ∈ S, g a ≠ 0) ∧
      (∀ a ∈ S, ‖a.2‖ = 1 → g a = project a.2) := by
  have a : modOne p.1 = modOne q.1 := by
    rw [one,modOne_add,show modOne 1 = 0 by simpa using modOne_integer 1,add_zero]
  have loop : wrap p = wrap q := Prod.ext a same.symm
  choose j hj using wrap_onto
  let g := f ∘ j
  have back (y : Strip) : g (wrap y) = f y := by
    have k := hj (wrap y)
    have m : modOne y.1 = modOne (j (wrap y)).1 := congrArg Prod.fst k.symm
    have e : (j (wrap y)).2 = y.2 := congrArg (fun v : Domain => v.2) k
    obtain ⟨n,en⟩ := lift_unique m
    exact (congrArg f (show j (wrap y) = (y.1+n,y.2) from Prod.ext en e)).trans (h.periodic y n)
  refine ⟨g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := wrap_onto x
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,← wrap_open.map_nhds_eq (wrap_cont.continuousAt (x := y)),
      tendsto_map'_iff,show g ∘ wrap = f from funext back,back]
    exact h.closed_continuous s loop hx
  · intro x hx
    obtain ⟨y,rfl⟩ := wrap_onto x
    rw [back]
    exact h.nonzero y hx
  · intro x hx hz
    obtain ⟨y,rfl⟩ := wrap_onto x
    have pq : pitch p y - pitch q y = 1 := by
      rw [pitch,pitch,one,← sub_sub,Int.floor_sub_one]
      omega
    rw [back,h.edge _ hx hz,pq,zpow_one]
    rfl

theorem Linked.to_rim (s : S ⊆ Tube) (h : Linked S p q)
    (one : q.1 = p.1 + 1) (same : q.2 = p.2) :
    ∃ g : Domain → Z, ContinuousOn g S ∧ (∀ a ∈ S, ‖g a‖ = 1) ∧
      (∀ a ∈ S, ‖a.2‖ = 1 → g a = a.2) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨g,cg,ng,bg⟩ := descend h s one same
  let v := project.symm ∘ g
  have cv : ContinuousOn v S := project.symm.continuous.comp_continuousOn cg
  have nv (a : Domain) (ha : a ∈ S) : ‖v a‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (project.symm.map_ne_zero_iff.mpr (ng a ha))
  refine ⟨fun a => ‖v a‖⁻¹ • v a,(cv.norm.inv₀ nv).smul cv,?_,?_⟩
  · intro a ha
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (nv a ha)]
  · intro a ha b
    simp [v,bg a ha b,b]

/-- On any closed subset of the tube missing a winding-one curve,
push to the rim preserving longitude and fixing all points already
on the rim. The map may depend on the closed subset. -/
theorem to_rim (c : IsClosed S) (s : S ⊆ Tube)
    {f : I → Strip} (cf : Continuous f) (hf : ∀ t, f t ∈ safe S)
    (one : (f 1).1 = (f 0).1 + 1) (same : (f 1).2 = (f 0).2) :
    ∃ g : Domain → Z, ContinuousOn g S ∧ (∀ a ∈ S, ‖g a‖ = 1) ∧
      (∀ a ∈ S, ‖a.2‖ = 1 → g a = a.2) :=
  (linked_connected c s cf hf 0 1).to_rim s one same

end
end Tame.Turn
end

/-! ## AmbientTransfer -/
section

/-! The coordinate change respects the round circle. Homeomorphisms carrying it to an unknot transport ambient isotopies by conjugation. -/
namespace Tame
open Set
open WeakSakuma (R3)
noncomputable section

def toR3L : Space ≃L[ℝ] R3 where
  toFun p := (p 0,p 1,p 2)
  invFun p := !₂[p.1,p.2.1,p.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

abbrev toR3 := toR3L.toHomeomorph

theorem toR3_round : toR3 '' roundCircle = WeakSakuma.roundCircle := by
  rw [roundCircle,← range_comp]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨Real.cos_sq_add_sin_sq t,rfl⟩
  intro hx
  obtain ⟨n,h⟩ := WeakSakuma.Ambient.is_round.mp hx
  let z : ℂ := ⟨x.1,x.2.1⟩
  have nz : ‖z‖ = 1 := n
  have c := Complex.norm_mul_cos_arg z
  have s := Complex.norm_mul_sin_arg z
  rw [nz,one_mul] at c s
  exact ⟨z.arg,Prod.ext c (Prod.ext s h.symm)⟩

def PreservesRound (H : Space ≃ₜ Space) : Prop := IsUnknot (H '' roundCircle)

namespace PreservesRound
variable {H J : Space ≃ₜ Space} {S : Set Space}

theorem push (he : PreservesRound H) (h : IsUnknot S) : IsUnknot (H '' S) :=
  (AmbientIsotopic.conjugate h H).trans he

theorem comp (he : PreservesRound H) (hj : PreservesRound J) : PreservesRound (H.trans J) := by
  have h := hj.push he
  rw [image_image] at h
  exact h

theorem symm (he : PreservesRound H) : PreservesRound H.symm := by
  have h := (AmbientIsotopic.conjugate he H.symm).symm
  rw [image_image,show (fun x => H.symm (H x)) = id from funext H.symm_apply_apply,
    image_id] at h
  exact h

theorem pullback (he : PreservesRound H) (h : IsUnknot (H '' S)) : IsUnknot S := by
  have h' := he.symm.push h
  rw [image_image,show (fun x => H.symm (H x)) = id from funext H.symm_apply_apply,
    image_id] at h'
  exact h'

end PreservesRound
end
end Tame
end

/-! ## Intrexagon.Diamond -/
section

/-!
# A ball with two prescribed poles

The open double cone in a product of a line and a square admits
an ambient homeomorphism onto the open Euclidean ball taking the
two cone points to any prescribed distinct points on the sphere.
-/
namespace Tame.Turn
open Set Function Topology Filter Bornology Metric
noncomputable section

def south : Strip := (-1,0)
def north : Strip := (1,0)
theorem align {w : Space} (nw : w ≠ 0) :
    ∃ A : Strip ≃L[ℝ] Space, A north = w ∧ A south = -w := by
  let v := toR3L.symm north
  have nv : v ≠ 0 := toR3L.symm.map_ne_zero_iff.mpr (by simp [north])
  let a := ‖w‖/‖v‖
  have pa : 0 < a := div_pos (norm_pos_iff.mpr nw) (norm_pos_iff.mpr nv)
  let B := (LinearEquiv.smulOfNeZero ℝ Space a pa.ne').toContinuousLinearEquiv
  have eq : ‖B v‖ = ‖w‖ := by
    change ‖a • v‖ = _
    rw [norm_smul,Real.norm_of_nonneg pa.le]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nv)
  let R := (ℝ ∙ (B v-w))ᗮ.reflection.toContinuousLinearEquiv
  let A := (toR3L.symm.trans B).trans R
  have e : A north = w := Submodule.reflection_sub eq
  refine ⟨A,e,?_⟩
  rw [show south = -north by simp [north,south],map_neg,e]

end
end Tame.Turn
end

/-! ## Intrexagon.BoxBall -/
section

/-!
# A box between two continuous graphs is an ambient ball
-/
namespace Tame.Stack
open Set Turn Function Filter Topology Bornology Metric
noncomputable section

theorem round_box :
    ∃ H : Strip ≃ₜ Space, ∀ p, (‖H p‖ < 1 ↔ ‖p‖ < 1) ∧
      (‖H p‖ ≤ 1 ↔ ‖p‖ ≤ 1) := by
  let A := toR3L.symm
  let S := A '' ball (0:Strip) 1
  let B := ball (0:Space) 1
  have cs : Convex ℝ S :=
    (convex_ball _ _).linear_image A.toLinearEquiv.toLinearMap
  have os : IsOpen S := A.toHomeomorph.isOpenMap _ isOpen_ball
  have ns : S ∈ 𝓝 0 := os.mem_nhds ⟨0,mem_ball_self zero_lt_one,map_zero _⟩
  have bs : IsVonNBounded ℝ S :=
    NormedSpace.isVonNBounded_of_isBounded _ (((isCompact_closedBall (0:Strip) 1).image
      A.continuous).isBounded.subset (image_mono ball_subset_closedBall))
  have cb : Convex ℝ B := convex_ball _ _
  have nb : B ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have bb : IsVonNBounded ℝ B := NormedSpace.isVonNBounded_of_isBounded _ isBounded_ball
  let g := gaugeRescaleHomeomorph S B cs ns bs cb nb bb
  let H := A.toHomeomorph.trans g
  have im : H '' ball (0:Strip) 1 = B := by
    have e : g '' S = B := by
      simpa only [os.interior_eq,show interior B = B from isOpen_ball.interior_eq] using
        image_gaugeRescaleHomeomorph_interior cs ns bs cb nb bb
    exact (image_image g A _).symm.trans e
  have cl : H '' closedBall (0:Strip) 1 = closedBall (0:Space) 1 := by
    rw [← closure_ball _ one_ne_zero,H.image_closure,im,closure_ball _ one_ne_zero]
  refine ⟨H,fun p => ⟨?_,?_⟩⟩
  · simpa only [im,B,mem_ball,dist_zero_right] using
      (H.injective.mem_set_image (s := ball (0:Strip) 1) (a := p))
  · simpa only [cl,mem_closedBall,dist_zero_right] using
      (H.injective.mem_set_image (s := closedBall (0:Strip) 1) (a := p))

variable {r s : Z → ℝ}

def normalize (c h : Z → ℝ) (cc : Continuous c) (ch : Continuous h)
    (hp : ∀ u, 0 < h u) : Strip ≃ₜ Strip where
  toFun p := ((p.1 - c p.2) / h p.2,p.2)
  invFun q := (q.1 * h q.2 + c q.2,q.2)
  left_inv p := by
    simp [div_mul_cancel₀ _ (hp _).ne']
  right_inv q := by
    simp [mul_div_cancel_right₀ _ (hp _).ne']
  continuous_toFun := ((continuous_fst.sub (cc.comp continuous_snd)).div
    (ch.comp continuous_snd) (fun p => (hp p.2).ne')).prodMk continuous_snd
  continuous_invFun := ((continuous_fst.mul (ch.comp continuous_snd)).add
    (cc.comp continuous_snd)).prodMk continuous_snd

def disk := closedBall (0:Z) 1

theorem disk_compact : IsCompact disk := isCompact_closedBall _ _
theorem center : (0:Z) ∈ disk := mem_closedBall_self zero_le_one

theorem disk_mem {u : Z} : u ∈ disk ↔ ‖u‖ ≤ 1 := by
  simp [disk,mem_closedBall]

theorem box_open {p : Strip} : ‖p‖ < 1 ↔ |p.1| < 1 ∧ ‖p.2‖ < 1 := by
  change max ‖p.1‖ ‖p.2‖ < 1 ↔ _
  rw [max_lt_iff,Real.norm_eq_abs]

theorem box_closed {p : Strip} : ‖p‖ ≤ 1 ↔ |p.1| ≤ 1 ∧ p.2 ∈ disk := by
  rw [norm_prod_le_iff,Real.norm_eq_abs,disk_mem]

/-- Only the order over the closed unit square is required. -/
theorem cube_between (cr : Continuous r) (cs : Continuous s)
    (ord : ∀ u ∈ disk, r u < s u) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ ∀ p,
      (‖H p‖ < 1 ↔ ‖p.2‖ < 1 ∧ r p.2 < p.1 ∧ p.1 < s p.2) ∧
      (‖H p‖ ≤ 1 ↔ p.2 ∈ disk ∧ r p.2 ≤ p.1 ∧ p.1 ≤ s p.2) := by
  let a := fun u => (s u - r u)/2
  have ac : Continuous a := (cs.sub cr).div_const _
  obtain ⟨x,dx,min⟩ := disk_compact.exists_isMinOn ⟨0,center⟩ ac.continuousOn
  let c := fun u => (s u + r u)/2
  let h := fun u => max (a x) (a u)
  have hp (u) : 0 < h u := (half_pos (sub_pos.mpr (ord x dx))).trans_le (le_max_left _ _)
  have val (u) (du : u ∈ disk) : h u = a u := max_eq_right (min du)
  let G := normalize c h ((cs.add cr).div_const _) (continuous_const.max ac) hp
  have rising : PL.Rising G := by
    refine ⟨fun _ => rfl,?_⟩
    intro x y e l
    change (x.1-c x.2) / h x.2 < (y.1-c y.2) / h y.2
    rw [e]
    exact div_lt_div_of_pos_right (sub_lt_sub_right l _) (hp _)
  refine ⟨G,rising.made,fun p => ?_⟩
  let y := p.2
  rw [box_open,box_closed]
  change (|(p.1 - c y) / h y| < 1 ∧ ‖y‖ < 1 ↔ _) ∧
    (|(p.1 - c y) / h y| ≤ 1 ∧ y ∈ disk ↔ _)
  rw [abs_div,abs_of_pos (hp y),div_lt_iff₀ (hp y),div_le_iff₀ (hp y),one_mul,
    abs_lt,abs_le]
  by_cases dy : y ∈ disk
  · rw [val y dy]
    unfold c a y
    constructor <;> constructor <;> rintro ⟨hx,hy⟩
    · exact ⟨hy,by linarith [hx.1],by linarith [hx.2]⟩
    · exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,hx⟩
    · exact ⟨hy,by linarith [hx.1],by linarith [hx.2]⟩
    · exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,hx⟩
  · have large : ¬ ‖y‖ < 1 := fun e => dy (disk_mem.mpr e.le)
    simp only [← show y = p.2 from rfl,dy,large,and_false,false_and,iff_self,and_self]

end
end Tame.Stack
end

/-! ## Intrexagon.Height -/
section

/-! A monotone interpolation on a compact family of parallel fibers. -/
namespace Tame.Vertical
open Set Filter Topology
noncomputable section
variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]

variable {M : Type*} [MetricSpace M]

def penalty (f : T → M) (z h : T → ℝ) (u : M) (a b : ℝ) (i : T) :=
  dist (f i) u + max (z i-a) 0 + max (b-h i) 0

def cost (f : T → M) (z h : T → ℝ) (u : M) (a b : ℝ) :=
  sInf (range (penalty f z h u a b))

structure Data (f : T → M) (z h : T → ℝ) : Prop where
  cf : Continuous f
  cz : Continuous z
  ch : Continuous h
  order : ∀ i j, f i = f j → (z i ≤ z j ↔ h i ≤ h j)

namespace Data
variable {f : T → M} {z h : T → ℝ}
omit [CompactSpace T] [Nonempty T] in
theorem swap (d : Data f z h) : Data f h z :=
  ⟨d.cf,d.ch,d.cz,fun i j e => (d.order i j e).symm⟩

omit [Nonempty T] in
private theorem compact (d : Data f z h) (u : M) (a b : ℝ) :
    IsCompact (range (penalty f z h u a b)) := by
  have := d.cf
  have := d.cz
  have := d.ch
  apply isCompact_range
  unfold penalty
  fun_prop

omit [Nonempty T] in
theorem cost_cont (d : Data f z h) {X : Type*} [TopologicalSpace X]
    {u : X → M} {a b : X → ℝ} (cu : Continuous u) (ca : Continuous a) (cb : Continuous b) :
    Continuous (fun x => cost f z h (u x) (a x) (b x)) := by
  unfold cost
  simp_rw [← image_univ]
  apply isCompact_univ.continuous_sInf (f := fun x => penalty f z h (u x) (a x) (b x))
  have := d.cf
  have := d.cz
  have := d.ch
  change Continuous (fun p : X × T => penalty f z h (u p.1) (a p.1) (b p.1) p.2)
  unfold penalty
  fun_prop

private theorem attained (d : Data f z h) (u : M) (a b : ℝ) :
    ∃ i, penalty f z h u a b i = cost f z h u a b :=
  (d.compact u a b).sInf_mem (range_nonempty _)

omit [Nonempty T] in
private theorem bound (d : Data f z h) (u : M) (a b : ℝ) (i : T) :
    cost f z h u a b ≤ penalty f z h u a b i :=
  csInf_le (d.compact u a b).bddBelow (mem_range_self _)

theorem nonneg (d : Data f z h) (u : M) (a b : ℝ) : 0 ≤ cost f z h u a b := by
  obtain ⟨i,e⟩ := d.attained u a b
  rw [← e]
  exact add_nonneg (add_nonneg dist_nonneg (le_max_right _ _)) (le_max_right _ _)

theorem cost_zero (d : Data f z h) {u : M} {a b : ℝ} :
    cost f z h u a b = 0 ↔ ∃ i, f i = u ∧ z i ≤ a ∧ b ≤ h i := by
  constructor
  · intro e
    obtain ⟨i,hit⟩ := d.attained u a b
    rw [e] at hit
    unfold penalty at hit
    have nd : 0 ≤ dist (f i) u := dist_nonneg
    have l := le_max_right (z i-a) (0:ℝ)
    have r := le_max_right (b-h i) (0:ℝ)
    refine ⟨i,dist_eq_zero.mp (by linarith),?_,?_⟩
    · linarith [le_max_left (z i-a) (0:ℝ)]
    · linarith [le_max_left (b-h i) (0:ℝ)]
  · rintro ⟨i,rfl,li,ri⟩
    refine le_antisymm ((d.bound _ _ _ i).trans ?_) (d.nonneg _ _ _)
    simp [penalty,sub_nonpos.mpr li,sub_nonpos.mpr ri]

theorem increasing (d : Data f z h) (u : M) (a : ℝ) :
    Monotone (cost f z h u a) := by
  intro b c bc
  obtain ⟨i,e⟩ := d.attained u a c
  refine (d.bound u a b i).trans (le_trans ?_ e.le)
  exact add_le_add le_rfl (max_le_max (sub_le_sub bc le_rfl) le_rfl)

theorem decreasing (d : Data f z h) (u : M) (b : ℝ) :
    Antitone (fun a => cost f z h u a b) := by
  intro a c ac
  obtain ⟨i,e⟩ := d.attained u a b
  refine (d.bound u c b i).trans (le_trans ?_ e.le)
  exact add_le_add (add_le_add le_rfl (max_le_max (sub_le_sub_left ac _) le_rfl)) le_rfl

theorem upper (d : Data f z h) (u : M) (a b R : ℝ) :
    ∃ s, 0 ≤ s ∧ R ≤ cost f z h u a (b+s) := by
  obtain ⟨M,le⟩ := (isCompact_range d.ch).bddAbove
  let s := max 0 (R+M-b)
  refine ⟨s,le_max_left _ _,?_⟩
  obtain ⟨i,e⟩ := d.attained u a (b+s)
  rw [← e]
  apply le_add_of_nonneg_of_le (add_nonneg dist_nonneg (le_max_right _ _))
  apply le_max_of_le_left
  have : h i ≤ M := le (mem_range_self i)
  linarith [show R+M-b ≤ s from le_max_right _ _]

theorem lower (d : Data f z h) (u : M) (a b R : ℝ) :
    ∃ s, s ≤ 0 ∧ R ≤ cost f z h u (b+s) a := by
  obtain ⟨M,le⟩ := (isCompact_range d.cz).bddBelow
  let s := min 0 (M-b-R)
  refine ⟨s,min_le_left _ _,?_⟩
  obtain ⟨i,e⟩ := d.attained u (b+s) a
  rw [← e]
  apply le_add_of_le_of_nonneg _ (le_max_right _ _)
  apply le_add_of_nonneg_of_le dist_nonneg
  apply le_max_of_le_left
  have : M ≤ z i := le (mem_range_self i)
  linarith [show s ≤ M-b-R from min_le_right _ _]

theorem prices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Data f z h) (u : E → M) (l : E →L[ℝ] ℝ)
    (cu : Continuous u) :
    Prices (fun x r => cost f z h (u x) (l x) (l x+r))
      (fun x r => cost f h z (u x) (l x+r) (l x)) := by
  have c := cu.comp (continuous_fst (Y := ℝ))
  have v := l.continuous.comp (continuous_fst (Y := ℝ))
  refine ⟨d.cost_cont c v (v.add continuous_snd),
    d.swap.cost_cont c (v.add continuous_snd) v,fun _ _ => d.nonneg _ _ _,
    fun _ _ => d.swap.nonneg _ _ _,
    fun x _ _ e => d.increasing (u x) (l x) (add_le_add le_rfl e),
    fun x _ _ e => d.swap.decreasing (u x) (l x) (add_le_add le_rfl e),
    ?_,fun x => d.upper (u x) (l x) (l x),fun x => d.swap.lower (u x) (l x) (l x)⟩
  intro x r s rs ar br
  obtain ⟨i,ix,iz,ih⟩ := d.cost_zero.mp ar
  obtain ⟨j,jx,jh,jz⟩ := d.swap.cost_zero.mp br
  have := (d.order i j (ix.trans jx.symm)).mp (iz.trans jz)
  linarith

end Data
end
end Tame.Vertical
end

/-! ## Intrexagon.Roof -/
section

/-!
# A continuous roof between two compact families

Both families may have arbitrary compact parameter spaces. Their
heights need only be weakly ordered at coincident projections. The
solution has strict inequalities at every point outside the overlap.
-/
namespace Tame.Vertical
open Set
noncomputable section

variable {M : Type*} [MetricSpace M]
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
  {B : Type*} [TopologicalSpace B] [CompactSpace B] [Nonempty B]
  {f : A → M} {g : B → M} {z : A → ℝ} {w : B → ℝ}

def Separates (f : A → M) (z : A → ℝ) (g : B → M) (w : B → ℝ) (r : M → ℝ) :=
  (∀ i, z i ≤ r (f i) ∧ (z i = r (f i) → ∃ j, g j = f i ∧ w j = z i)) ∧
  (∀ j, r (g j) ≤ w j ∧ (r (g j) = w j → ∃ i, f i = g j ∧ z i = w j))

/-- This works over any metric base. To confine the roof to a height
window over a compact disk include the full bottom and top in the
two families. -/
theorem roof (cf : Continuous f) (cz : Continuous z) (cg : Continuous g) (cw : Continuous w)
    (order : ∀ i j, f i = g j → z i ≤ w j) :
    ∃ r : M → ℝ, Continuous r ∧ Separates f z g w r := by
  have d : Data f z z := ⟨cf,cz,cz,fun _ _ _ => Iff.rfl⟩
  have e : Data g w w := ⟨cg,cw,cw,fun _ _ _ => Iff.rfl⟩
  obtain ⟨U,hu⟩ := (isCompact_range cz).bddAbove
  obtain ⟨L,hl⟩ := (isCompact_range cw).bddBelow
  let a (u : M) (s : ℝ) := cost f z z u U s
  let b (u : M) (s : ℝ) := cost g w w u s L
  have p : Prices a b := by
    refine ⟨d.cost_cont continuous_fst continuous_const continuous_snd,
      e.cost_cont continuous_fst continuous_snd continuous_const,
      fun _ _ => d.nonneg _ _ _,fun _ _ => e.nonneg _ _ _,fun x => d.increasing x U,
      fun x => e.decreasing x L,?_,?_,?_⟩
    · intro x r s rs az bz
      obtain ⟨i,fi,_,hi⟩ := d.cost_zero.mp az
      obtain ⟨j,gj,hj,_⟩ := e.cost_zero.mp bz
      exact rs.not_ge (hi.trans ((order i j (fi.trans gj.symm)).trans hj))
    · intro x R
      simpa only [zero_add,a] using d.upper x U 0 R
    · intro x R
      simpa only [zero_add,b] using e.lower x L 0 R
  obtain ⟨r,c,h⟩ := p.solve
  have eq (x : M) : a x (r x) = 0 ↔ b x (r x) = 0 := by
    have bal := (h x (r x)).mpr rfl
    unfold Balance at bal
    rw [← bal,mul_eq_zero,or_iff_right (Real.exp_pos _).ne']
  refine ⟨r,c,?_,?_⟩
  · intro i
    have le (u : r (f i) ≤ z i) : ∃ j, g j = f i ∧ w j ≤ r (f i) := by
      have hb := (eq (f i)).mp (d.cost_zero.mpr ⟨i,rfl,hu (mem_range_self _),u⟩)
      obtain ⟨j,gj,hj,_⟩ := e.cost_zero.mp hb
      exact ⟨j,gj,hj⟩
    refine ⟨le_of_not_gt ?_,?_⟩
    · intro lt
      obtain ⟨j,gj,hj⟩ := le lt.le
      exact lt.not_ge ((order i j gj.symm).trans hj)
    · intro zt
      obtain ⟨j,gj,hj⟩ := le zt.ge
      exact ⟨j,gj,le_antisymm (hj.trans_eq zt.symm) (order i j gj.symm)⟩
  · intro j
    have le (u : w j ≤ r (g j)) : ∃ i, f i = g j ∧ r (g j) ≤ z i := by
      have ha := (eq (g j)).mpr (e.cost_zero.mpr ⟨j,rfl,u,hl (mem_range_self _)⟩)
      obtain ⟨i,fi,_,hi⟩ := d.cost_zero.mp ha
      exact ⟨i,fi,hi⟩
    refine ⟨le_of_not_gt ?_,?_⟩
    · intro lt
      obtain ⟨i,fi,hi⟩ := le lt.le
      exact lt.not_ge (hi.trans (order i j fi))
    · intro zt
      obtain ⟨i,fi,hi⟩ := le zt.ge
      exact ⟨i,fi,le_antisymm (order i j fi) (zt.ge.trans hi)⟩

end
end Tame.Vertical
end

/-! ## Intrexagon.SetRoof -/
section

/-!
# A pair of ordered roofs over a compact base

Use the entire graph of the first roof as an additional constraint for
the second. Strict separation then holds even where the middle family
has empty fiber.
-/
namespace Tame.Stack
open Set Turn
noncomputable section

variable {A B C : Set Strip} {D : Set Z} {r : Z → ℝ}

def Under (A B : Set Strip) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, p.2 = q.2 → p.1 ≤ q.1

def Splits (A B : Set Strip) (r : Z → ℝ) : Prop :=
  (∀ p ∈ A, p.1 ≤ r p.2 ∧ (p.1 = r p.2 → p ∈ B)) ∧
  (∀ p ∈ B, r p.2 ≤ p.1 ∧ (r p.2 = p.1 → p ∈ A))

theorem pair (ca : IsCompact A) (cb : IsCompact B) (na : A.Nonempty) (nb : B.Nonempty)
    (ab : Under A B) : ∃ r, Continuous r ∧ Splits A B r := by
  let : Nonempty A := na.to_subtype
  let : Nonempty B := nb.to_subtype
  let : CompactSpace A := isCompact_iff_compactSpace.mp ca
  let : CompactSpace B := isCompact_iff_compactSpace.mp cb
  obtain ⟨r,cr,left,right⟩ := Vertical.roof
    (show Continuous (fun p : A => p.val.2) from continuous_subtype_val.snd)
    (show Continuous (fun p : A => p.val.1) from continuous_subtype_val.fst)
    (show Continuous (fun p : B => p.val.2) from continuous_subtype_val.snd)
    (show Continuous (fun p : B => p.val.1) from continuous_subtype_val.fst)
    (fun p q => ab _ p.property _ q.property)
  refine ⟨r,cr,?_,?_⟩
  · intro p hp
    refine ⟨(left ⟨p,hp⟩).1,?_⟩
    intro eq
    obtain ⟨q,hq,zq⟩ := (left ⟨p,hp⟩).2 eq
    exact (show q.val = p from Prod.ext zq hq) ▸ q.property
  · intro p hp
    refine ⟨(right ⟨p,hp⟩).1,?_⟩
    intro eq
    obtain ⟨q,hq,zq⟩ := (right ⟨p,hp⟩).2 eq
    exact (show q.val = p from Prod.ext zq hq) ▸ q.property

theorem Splits.lt_left (s : Splits A B r) {p : Strip} (ha : p ∈ A) (hb : p ∉ B) :
    p.1 < r p.2 := (s.1 p ha).1.lt_of_ne (fun eq => hb ((s.1 p ha).2 eq))

theorem Splits.lt_right (s : Splits A B r) {p : Strip} (hb : p ∈ B) (ha : p ∉ A) :
    r p.2 < p.1 := (s.2 p hb).1.lt_of_ne (fun eq => ha ((s.2 p hb).2 eq))

theorem Splits.touch (s : Splits A B r) {p : Strip} (ha : p ∈ A) (hb : p ∈ B) :
    r p.2 = p.1 := le_antisymm (s.2 p hb).1 (s.1 p ha).1

structure Ordered (A B C : Set Strip) : Prop where
  ab : Under A B
  bc : Under B C
  ac : Under A C
  gap : Disjoint A C

theorem Ordered.roofs (h : Ordered A B C) (ca : IsCompact A) (cb : IsCompact B)
    (cc : IsCompact C) (na : A.Nonempty) (nc : C.Nonempty) (cd : IsCompact D) :
    ∃ r s, Continuous r ∧ Continuous s ∧ Splits A (B ∪ C) r ∧ Splits (A ∪ B) C s ∧
    ∀ u ∈ D, r u < s u := by
  have ab : Under A (B ∪ C) := by
    rintro p ha q (hb|hc)
    · exact h.ab p ha q hb
    · exact h.ac p ha q hc
  obtain ⟨r,cr,lo⟩ := pair ca (cb.union cc) na (nc.mono subset_union_right) ab
  let G := (fun u => (r u,u)) '' D
  have cg : IsCompact G := cd.image (cr.prodMk continuous_id)
  have above (p) (hc : p ∈ C) : r p.2 < p.1 :=
    lo.lt_right (Or.inr hc) (fun hp => disjoint_left.mp h.gap hp hc)
  have bc : Under ((A ∪ B) ∪ G) C := by
    rintro p ((ha|hb)|⟨u,_,rfl⟩) q hc e
    · exact h.ac p ha q hc e
    · exact h.bc p hb q hc e
    · exact (congrArg r e).le.trans (above q hc).le
  obtain ⟨s,cs,hi⟩ := pair ((ca.union cb).union cg) cc
    (na.mono (subset_union_left.trans subset_union_left)) nc bc
  have out (u : Z) : (r u,u) ∉ C := fun hc => (lt_irrefl (r u)) (above _ hc)
  refine ⟨r,s,cr,cs,lo,⟨fun p hp => ?_,fun p hc => ?_⟩,fun u hu => ?_⟩
  · exact hi.1 p (Or.inl hp)
  · refine ⟨(hi.2 p hc).1,fun e => ?_⟩
    rcases (hi.2 p hc).2 e with ok|⟨u,_,rfl⟩
    · exact ok
    · exact False.elim (out _ hc)
  · exact hi.lt_left (Or.inr ⟨u,hu,rfl⟩) (out u)

end
end Tame.Stack
end

/-! ## Intrexagon.Layer -/
section

/-!
# A ball containing the middle of three compact layers

Either outer layer can be empty. Only the order on common fibers
matters. The two horizontal end disks enforce the size bound.
-/
namespace Tame.Stack
open Set Turn Metric
noncomputable section
variable {A M C : Set Strip} {p : Strip}

def cap (z : ℝ) := (fun u => (z,u)) '' disk

theorem cap_compact (z) : IsCompact (cap z) :=
  disk_compact.image (continuous_const.prodMk continuous_id)

theorem cap_mem {z : ℝ} : p ∈ cap z ↔ p.1 = z ∧ p.2 ∈ disk := by
  constructor
  · rintro ⟨u,du,rfl⟩
    exact ⟨rfl,du⟩
  · rintro ⟨e,du⟩
    exact ⟨p.2,du,Prod.ext e.symm rfl⟩

theorem cap_exists (z) : (cap z).Nonempty := ⟨(z,0),cap_mem.mpr ⟨rfl,center⟩⟩

structure Layers (A M C : Set Strip) : Prop where
  ca : IsCompact A
  cm : IsCompact M
  cc : IsCompact C
  left : ∀ p ∈ A, |p.1| < 1
  mid : ∀ p ∈ M, ‖p‖ < 1
  right : ∀ p ∈ C, |p.1| < 1
  order : Ordered A M C

theorem Layers.padded (d : Layers A M C) :
    Ordered (A ∪ cap (-1)) M (C ∪ cap 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro p (ha|bot) q hm e
    · exact d.order.ab p ha q hm e
    · exact (cap_mem.mp bot).1.le.trans (abs_lt.mp (box_open.mp (d.mid q hm)).1).1.le
  · rintro p hm q (hc|top) e
    · exact d.order.bc p hm q hc e
    · exact (abs_lt.mp (box_open.mp (d.mid p hm)).1).2.le.trans (cap_mem.mp top).1.ge
  · rintro p (ha|bot) q (hc|top) e
    · exact d.order.ac p ha q hc e
    · exact (abs_lt.mp (d.left p ha)).2.le.trans (cap_mem.mp top).1.ge
    · exact (cap_mem.mp bot).1.le.trans (abs_lt.mp (d.right q hc)).1.le
    · rw [(cap_mem.mp bot).1,(cap_mem.mp top).1]
      norm_num
  · apply disjoint_left.mpr
    rintro p (ha|bot) (hc|top)
    · exact disjoint_left.mp d.order.gap ha hc
    · exact (abs_lt.mp (d.left p ha)).2.ne (cap_mem.mp top).1
    · exact (abs_lt.mp (d.right p hc)).1.ne' (cap_mem.mp bot).1
    · linarith [(cap_mem.mp bot).1,(cap_mem.mp top).1]

structure Encloses {E : Type*} [NormedAddCommGroup E] (A M C : Set Strip) (H : Strip ≃ₜ E) : Prop where
  size : ∀ p, ‖H p‖ ≤ 1 → ‖p‖ ≤ 1
  closed : ∀ p ∈ M, ‖H p‖ ≤ 1
  open_mid : ∀ p ∈ M, p ∉ A ∪ C → ‖H p‖ < 1
  outside : ∀ p ∈ A ∪ C, p ∉ M → 1 < ‖H p‖
  boundary : ∀ p ∈ A ∪ C, 1 ≤ ‖H p‖

theorem Layers.cube (d : Layers A M C) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ Encloses A M C H := by
  let X := A ∪ cap (-1)
  let Y := C ∪ cap 1
  obtain ⟨r,s,cr,cs,lo,hi,lt⟩ := d.padded.roofs (d.ca.union (cap_compact _)) d.cm
    (d.cc.union (cap_compact _)) ((cap_exists _).mono subset_union_right)
    ((cap_exists _).mono subset_union_right) disk_compact
  obtain ⟨H,approx,h⟩ := cube_between cr cs lt
  have hor (p : Strip) (hp : p ∈ M) : |p.1| < 1 := (box_open.mp (d.mid p hp)).1
  have left (p : Strip) (ha : p ∈ A) : p ∈ X := Or.inl ha
  have right (p : Strip) (hc : p ∈ C) : p ∈ Y := Or.inl hc
  refine ⟨H,approx,?_,?_,?_,?_,?_⟩
  · intro p inn
    obtain ⟨hp,pr,ps⟩ := (h p).2.mp inn
    have b : ((-1:ℝ),p.2) ∈ X := Or.inr (cap_mem.mpr ⟨rfl,hp⟩)
    have t : ((1:ℝ),p.2) ∈ Y := Or.inr (cap_mem.mpr ⟨rfl,hp⟩)
    exact box_closed.mpr ⟨abs_le.mpr ⟨(lo.1 _ b).1.trans pr,ps.trans (hi.2 _ t).1⟩,hp⟩
  · intro p hm
    exact (h p).2.mpr ⟨disk_mem.mpr (box_open.mp (d.mid p hm)).2.le,
      (lo.2 _ (Or.inl hm)).1,(hi.1 _ (Or.inr hm)).1⟩
  · intro p hm outside
    have nx : p ∉ X := by
      rintro (ha|bot)
      · exact outside (Or.inl ha)
      · exact (abs_lt.mp (hor p hm)).1.ne' (cap_mem.mp bot).1
    have ny : p ∉ Y := by
      rintro (hc|top)
      · exact outside (Or.inr hc)
      · exact (abs_lt.mp (hor p hm)).2.ne (cap_mem.mp top).1
    exact (h p).1.mpr ⟨(box_open.mp (d.mid p hm)).2,lo.lt_right (Or.inl hm) nx,
      hi.lt_left (Or.inr hm) ny⟩
  · intro p hp nm
    apply lt_of_not_ge
    intro inn
    obtain ⟨_,pr,ps⟩ := (h p).2.mp inn
    rcases hp with ha|hc
    · have nx := disjoint_left.mp d.padded.gap (left _ ha)
      exact (lo.lt_left (left _ ha) (fun m => m.elim nm nx)).not_ge pr
    · have ny := disjoint_left.mp d.padded.gap.symm (right _ hc)
      exact (hi.lt_right (right _ hc) (fun m => m.elim ny nm)).not_ge ps
  · intro p hp
    apply le_of_not_gt
    intro inn
    obtain ⟨_,pr,ps⟩ := (h p).1.mp inn
    rcases hp with ha|hc
    · exact pr.not_ge (lo.1 p (left _ ha)).1
    · exact ps.not_ge (hi.2 p (right _ hc)).1

end
end Tame.Stack
end

/-! ## Intrexagon.Window -/
section

/-!
# Finding an arc of changing directions

The base point has parameter t. Parametrize its complement by (t,t+1).
Between consecutive passages through a positive height there is an
arc on which all directions cannot be the same. The height can be
chosen to keep the arc outside a specified plane.
-/
namespace Tame.View
open Set Filter Topology Ray
noncomputable section

abbrev Form := Space →L[ℝ] ℝ

def ray (K : Knot) (t u : ℝ) := K.curve u - K.curve t

def height (K : Knot) (t : ℝ) (L : Form) (u : ℝ) : ℝ := L (ray K t u)

def Turns (K : Knot) (t : ℝ) (I : Set ℝ) : Prop :=
  ∀ n : Space, ∃ u ∈ I, K.curve u ∉ axisLine (K.curve t) n

structure Window (K : Knot) (t : ℝ) (I : Set ℝ) : Prop where
  opened : IsOpen I
  conn : IsPreconnected I
  sub : I ⊆ Ioo t (t+1)
  turn : Turns K t I

variable {K : Knot} {t x a b : ℝ} {L : Form} {I : Set ℝ}

theorem ray_cont (K : Knot) (t : ℝ) : Continuous (ray K t) :=
  K.continuous.sub continuous_const

theorem height_cont (K : Knot) (t : ℝ) (L : Form) : Continuous (height K t L) :=
  L.continuous.comp (ray_cont K t)

theorem ray_ne (hx : x ∈ Ioo t (t+1)) (K : Knot) : ray K t x ≠ 0 :=
  sub_ne_zero.mpr (knot_distinct K hx.1 hx.2).symm

theorem self_inj (K : Knot) (t : ℝ) : InjOn K.curve (Ioo t (t+1)) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact (knot_distinct K h (by linarith [hx.1,hy.2]) he).elim
  · exact h
  · exact (knot_distinct K h (by linarith [hy.1,hx.2]) he.symm).elim

theorem Window.nonempty (w : Window K t I) : I.Nonempty := by
  obtain ⟨u,h,_⟩ := w.turn 0
  exact ⟨u,h⟩

theorem height_hits_turn (ta : t < a) (ab : a < b) (bt : b < t+1)
    (eq : height K t L a = height K t L b) (nz : height K t L a ≠ 0) :
    Turns K t (Ioo a b) := by
  intro n
  by_contra! line
  have sub : Icc a b ⊆ K.curve ⁻¹' axisLine (K.curve t) n := by
    rw [← closure_Ioo ab.ne]
    exact closure_minimal (fun u hu => line u hu)
      ((axisLine_closed _ _).preimage K.continuous)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (sub (left_mem_Icc.mpr ab.le))
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (sub (right_mem_Icc.mpr ab.le))
  unfold height ray at eq nz
  rw [← hr, ← hs, map_smul, map_smul,smul_eq_mul,smul_eq_mul] at eq
  rw [← hr, map_smul,smul_eq_mul] at nz
  have rs := mul_right_cancel₀ (right_ne_zero_of_mul nz) eq
  have same : K.curve a - K.curve t = K.curve b - K.curve t := by
    rw [←hr,←hs,rs]
  exact knot_distinct K ab (by linarith) (sub_left_inj.mp same)

theorem window_of_height (hx : x ∈ Ioo t (t+1)) (pos : 0 < height K t L x) :
    ∃ I : Set ℝ, Window K t I ∧ ∀ u ∈ I, 0 < height K t L u := by
  let h := height K t L
  have ch : Continuous h := height_cont K t L
  have z : h t = 0 := by simp [h,height,ray]
  have z' : h (t+1) = 0 := by simp [h,height,ray,K.periodic t]
  let m := h x / 2
  have pm : 0 < m := half_pos pos
  have lt : m < h x := half_lt_self pos
  let S := {u : ℝ | h u = m}
  have closed : IsClosed S := isClosed_eq ch continuous_const
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc hx.1.le ch.continuousOn
    (show m ∈ Icc (h t) (h x) by rw [z]; exact ⟨pm.le,lt.le⟩)
  obtain ⟨q,hq,g⟩ := intermediate_value_Icc' hx.2.le ch.continuousOn
    (show m ∈ Icc (h (t+1)) (h x) by rw [z']; exact ⟨pm.le,lt.le⟩)
  obtain ⟨a,⟨⟨ta,ax⟩,ea⟩,ma⟩ :=
    (isCompact_Icc.inter_right closed).exists_isMaxOn
      (show (Icc t x ∩ S).Nonempty from ⟨p,hp,e⟩) continuousOn_id
  obtain ⟨b,⟨⟨xb,bt⟩,eb⟩,mb⟩ :=
    (isCompact_Icc.inter_right closed).exists_isMinOn
      (show (Icc x (t+1) ∩ S).Nonempty from ⟨q,hq,g⟩) continuousOn_id
  change h a = m at ea
  change h b = m at eb
  have ta' := ta.lt_of_ne (by rintro rfl; exact pm.ne (z.symm.trans ea))
  have ax' := ax.lt_of_ne (by rintro rfl; exact lt.ne ea.symm)
  have xb' := xb.lt_of_ne (by rintro rfl; exact lt.ne eb.symm)
  have bt' := bt.lt_of_ne (by rintro e; rw [e,z'] at eb; exact pm.ne eb)
  refine ⟨Ioo a b,⟨isOpen_Ioo,isPreconnected_Ioo,Ioo_subset_Ioo ta bt,
    height_hits_turn (K := K) (L := L) ta' (ax'.trans xb') bt' (ea.trans eb.symm)
      (ea.symm ▸ pm.ne' : h a ≠ 0)⟩,?_⟩
  intro y hy
  change 0 < h y
  by_contra! low
  rcases le_total y x with yx|xy
  · obtain ⟨u,hu,eu⟩ := intermediate_value_Icc yx ch.continuousOn
      (show m ∈ Icc (h y) (h x) from ⟨low.trans pm.le,lt.le⟩)
    have le : u ≤ a := ma (show u ∈ Icc t x ∩ S from
      ⟨⟨ta.trans (hy.1.le.trans hu.1),hu.2⟩,eu⟩)
    exact (hy.1.trans_le hu.1).not_ge le
  · obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' xy ch.continuousOn
      (show m ∈ Icc (h y) (h x) from ⟨low.trans pm.le,lt.le⟩)
    have le : b ≤ u := mb (show u ∈ Icc x (t+1) ∩ S from
      ⟨⟨hu.1,hu.2.trans (hy.2.le.trans bt)⟩,eu⟩)
    exact (hu.2.trans_lt hy.2).not_ge le

theorem first_window (K : Knot) (t : ℝ) : ∃ I : Set ℝ, Window K t I := by
  have hx : t+1/2 ∈ Ioo t (t+1) := ⟨by linarith,by linarith⟩
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℝ (ray_ne hx K)
  let L : Form := ⟨f,f.continuous_of_finiteDimensional⟩
  have pos : 0 < height K t L (t+1/2) := by
    change 0 < f _
    exact hf.symm ▸ zero_lt_one
  obtain ⟨I,w,_⟩ := window_of_height hx pos
  exact ⟨I,w⟩

end
end Tame.View
end

/-! ## Intrexagon.TwoPlanes -/
section

/-!
# Incompatible requirements on two viewing planes

Returns are recorded on the actual line through the base point and the
viewer. Positive multiples point toward the viewer. The contradiction
uses only one viewer in the second arc and one plane for the first.
-/
namespace Tame.View
open Set Filter Topology Ray
noncomputable section

/-- Every scale has an ambient ball neighborhood with two passages.
Use the period beginning at the first passage. -/
def RegularAt (K : Knot) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (H : Space ≃ₜ Space) (a b : ℝ),
    a < t ∧ t < b ∧ b < a+1 ∧
    (∀ y, ‖H y‖ ≤ 1 → dist y (K.curve t) < ε) ∧
    (∀ u ∈ Ico a (a+1),
      (‖H (K.curve u)‖ < 1 ↔ a < u ∧ u < b) ∧
      (‖H (K.curve u)‖ ≤ 1 ↔ u ≤ b))

/-- Orient the normal to be positive on the right. -/
structure Separates (K : Knot) (t : ℝ) (L : Form) : Prop where
  sides : ∃ δ : ℝ, 0 < δ ∧
    (∀ u ∈ Ioo (t-δ) t, height K t L u ≤ 0) ∧
    (∀ u ∈ Ioo t (t+δ), 0 ≤ height K t L u)
  left : ∃ᶠ u in 𝓝[<] t, height K t L u < 0
  right : ∃ᶠ u in 𝓝[>] t, 0 < height K t L u

def Above (K : Knot) (t p u : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ray K t u = r • ray K t p

def Below (K : Knot) (t p u : ℝ) : Prop :=
  ∃ r : ℝ, r < 0 ∧ ray K t u = r • ray K t p

/-- Either lower mates on both halves, or both kinds on one half. -/
def Returns (K : Knot) (t p : ℝ) : Prop :=
  ((∃ᶠ u in 𝓝[<] t, Below K t p u) ∧ (∃ᶠ u in 𝓝[>] t, Below K t p u)) ∨
  ((∃ᶠ u in 𝓝[<] t, Below K t p u) ∧ (∃ᶠ u in 𝓝[<] t, Above K t p u)) ∨
  ((∃ᶠ u in 𝓝[>] t, Below K t p u) ∧ (∃ᶠ u in 𝓝[>] t, Above K t p u))

/-- A nonconstant direction in the plane through the base point is
required separately by the window hypothesis. -/
def Planar (K : Knot) (t : ℝ) (I : Set ℝ) : Prop :=
  ∃ L : Form, L ≠ 0 ∧ ∀ u ∈ I, height K t L u = 0

variable {K : Knot} {t p u : ℝ} {L : Form} {I J : Set ℝ}

theorem Above.pos (h : Above K t p u) (pos : 0 < height K t L p) :
    0 < height K t L u := by
  obtain ⟨r,pr,e⟩ := h
  unfold height
  rw [e,map_smul,smul_eq_mul]
  exact mul_pos pr pos

theorem Below.neg (h : Below K t p u) (pos : 0 < height K t L p) :
    height K t L u < 0 := by
  obtain ⟨r,pr,e⟩ := h
  unfold height
  rw [e,map_smul,smul_eq_mul]
  exact mul_neg_of_neg_of_pos pr pos

theorem Separates.no_returns (s : Separates K t L) (pos : 0 < height K t L p) :
    ¬ Returns K t p := by
  obtain ⟨δ,pd,l,r⟩ := s.sides
  have noL : ¬ ∃ᶠ u in 𝓝[<] t, Above K t p u := by
    intro hit
    obtain ⟨v,hv,a⟩ := frequently_iff.mp hit (Ioo_mem_nhdsLT (sub_lt_self t pd))
    exact (a.pos pos).not_ge (l _ hv)
  have noR : ¬ ∃ᶠ u in 𝓝[>] t, Below K t p u := by
    intro hit
    obtain ⟨v,hv,a⟩ := frequently_iff.mp hit (Ioo_mem_nhdsGT (lt_add_of_pos_right t pd))
    exact (a.neg pos).not_ge (r _ hv)
  rintro (⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩)
  · exact noR h
  · exact noL h
  · exact noR h

theorem Separates.outside (s : Separates K t L) :
    ∃ I : Set ℝ, Window K t I ∧ ∀ u ∈ I, 0 < height K t L u := by
  obtain ⟨x,hx,pos⟩ := frequently_iff.mp s.right (Ioo_mem_nhdsGT (lt_add_one t))
  exact window_of_height hx pos

/-- There is no family supplying both the plane separation and the
return alternative in every arc of changing direction. -/
theorem two_planes (K : Knot) (t : ℝ)
    (all : ∀ I : Set ℝ, Window K t I →
        (∃ L : Form, Separates K t L) ∧ ∃ p ∈ I, Returns K t p) : False := by
  obtain ⟨I,w⟩ := first_window K t
  obtain ⟨⟨L,s⟩,_⟩ := all I w
  obtain ⟨J,v,hJ⟩ := s.outside
  obtain ⟨_,p,hp,ret⟩ := all J v
  exact s.no_returns (hJ p hp) ret

end
end Tame.View
end

/-! ## Intrexagon.Passage -/
section

/-!
# Recovering the two passages from order on closed parameter pieces

Work with an ambient coordinate chart. The chart may depend on the
requested scale and may include horizontal repairs. No assumption on
the number of visits to a fiber is used.
-/
namespace Tame.Stack
open Set Turn Metric Ray
noncomputable section

def trace (G : Space ≃ₜ Strip) (K : Knot) : ℝ → Strip := G ∘ K.curve

def Chunk (k : ℝ → Strip) (P : Set ℝ) := (k '' P) ∩ closedBall (0:Strip) 1

def Before (k : ℝ → Strip) (P Q : Set ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ Q, ‖k i‖ ≤ 1 → ‖k j‖ ≤ 1 → (k i).2 = (k j).2 → (k i).1 ≤ (k j).1

structure Division (k : ℝ → Strip) (L a b R : ℝ) (P Q : Set ℝ) : Prop where
  cp : IsCompact P
  cq : IsCompact Q
  cover : P ∪ Q = Icc L a ∪ Icc b R
  disj : Disjoint P Q
  pm : Before k P (Icc a b)
  mq : Before k (Icc a b) Q
  pq : Before k P Q

structure Window (k : ℝ → Strip) (L a b R : ℝ) : Prop where
  la : L < a
  ab : a < b
  br : b < R
  len : R < L + 1
  inner : ∀ i ∈ Icc a b, ‖k i‖ < 1
  ends : ∀ i ∈ Icc L R, ‖k i‖ ≤ 1 → |(k i).1| < 1
  remote : ∀ i ∈ Icc R (L+1), 1 < ‖k i‖

variable {k : ℝ → Strip} {P Q : Set ℝ} {K : Knot} {G : Space ≃ₜ Strip} {L a b R : ℝ}

theorem Chunk.mem {p : Strip} : p ∈ Chunk k P ↔ p ∈ k '' P ∧ ‖p‖ ≤ 1 := by
  simp [Chunk,mem_closedBall]

theorem Chunk.compact (ck : Continuous k) (cp : IsCompact P) : IsCompact (Chunk k P) :=
  (cp.image ck).inter_right isClosed_closedBall

theorem Before.under (h : Before k P Q) : Under (Chunk k P) (Chunk k Q) := by
  intro p hp q hq
  obtain ⟨⟨i,hi,rfl⟩,bi⟩ := Chunk.mem.mp hp
  obtain ⟨⟨j,hj,rfl⟩,bj⟩ := Chunk.mem.mp hq
  exact h i hi j hj bi bj

theorem Window.inside (w : Window k L a b R) : Icc a b ⊆ Icc L R :=
  Icc_subset_Icc w.la.le w.br.le

theorem Window.ends_inside (w : Window k L a b R) : Icc L a ∪ Icc b R ⊆ Icc L R :=
  union_subset (Icc_subset_Icc le_rfl (w.ab.trans w.br).le)
    (Icc_subset_Icc (w.la.trans w.ab).le le_rfl)

theorem Window.bound (w : Window k L a b R) (s : P ⊆ Icc L R) :
    ∀ p ∈ Chunk k P, |p.1| < 1 := by
  intro p hp
  obtain ⟨⟨i,hi,rfl⟩,bi⟩ := Chunk.mem.mp hp
  exact w.ends i (s hi) bi

theorem trace_inj (G : Space ≃ₜ Strip) (K : Knot) (h : R < L+1) :
    InjOn (trace G K) (Icc L R) := by
  intro i hi j hj e
  have eq : K.curve i = K.curve j := G.injective e
  rcases lt_trichotomy i j with ij|ij|ji
  · exact False.elim (knot_distinct K ij (by linarith [hi.1,hj.2]) eq)
  · exact ij
  · exact False.elim (knot_distinct K ji (by linarith [hj.1,hi.2]) eq.symm)

theorem Division.sub (d : Division k L a b R P Q) (w : Window k L a b R) :
    P ∪ Q ⊆ Icc L R := d.cover ▸ w.ends_inside

theorem Division.layers (d : Division k L a b R P Q) (w : Window k L a b R)
    (ck : Continuous k) (inj : InjOn k (Icc L R)) :
    Layers (Chunk k P) (Chunk k (Icc a b)) (Chunk k Q) := by
  refine ⟨Chunk.compact ck d.cp,Chunk.compact ck isCompact_Icc,Chunk.compact ck d.cq,
    w.bound (subset_union_left.trans (d.sub w)),?_,
    w.bound (subset_union_right.trans (d.sub w)),d.pm.under,d.mq.under,d.pq.under,?_⟩
  · rintro _ ⟨⟨i,hi,rfl⟩,_⟩
    exact w.inner i hi
  · apply disjoint_left.mpr
    rintro _ ⟨⟨i,hi,rfl⟩,_⟩ ⟨⟨j,hj,e⟩,_⟩
    have eq := inj (d.sub w (Or.inr hj)) (d.sub w (Or.inl hi)) e
    exact disjoint_left.mp d.disj hi (eq ▸ hj)

end
end Tame.Stack
end

/-! ## Intrexagon.FreeLevels -/
section

/-!
# Free levels on the central line

Compactness and the absence of a projected constant subarc only on the
chosen line suffice. A cut in parameter space disconnects the compact
fiber and hence also disconnects its injective height image.
-/
namespace Tame.Stack
open Set Turn Metric Topology Filter
noncomputable section
variable {k : ℝ → Strip} {I : Set ℝ} {v : Z}

def Thin (k : ℝ → Strip) (I : Set ℝ) (v : Z) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → (k i).2 = v → (k j).2 = v →
    ∃ w ∈ Ioo i j, (k w).2 ≠ v

theorem Thin.mono {J : Set ℝ} (h : Thin k I v) (s : J ⊆ I) : Thin k J v :=
  fun i hi j hj => h i (s hi) j (s hj)

/-- A projected fiber omits points arbitrarily close on the right
whenever the parameter set contains a right neighborhood. -/
theorem Thin.frequently_ne (h : Thin k I v) {x : ℝ} (m : I ∈ 𝓝[>] x) :
    ∃ᶠ y in 𝓝[>] x, (k y).2 ≠ v := by
  by_contra! bad
  obtain ⟨z,l,a⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (inter_mem m bad)
  obtain ⟨y,p,q⟩ := exists_between (show x < z from l)
  have b := a (show y ∈ Ioc x z from ⟨p,q.le⟩)
  have c := a (show z ∈ Ioc x z from ⟨l,le_rfl⟩)
  obtain ⟨t,w,d⟩ := h _ b.1 _ c.1 q b.2 c.2
  exact d (a ⟨p.trans w.1,w.2.le⟩).2

/-- To rule out a new constant interval, check only newly created visits. -/
theorem Thin.preserve {g : ℝ → Strip} (h : Thin k I v) (o : OrdConnected I)
    (change : ∀ x ∈ I, I ∈ 𝓝[>] x → (g x).2 = v → (k x).2 ≠ v →
      ∃ᶠ y in 𝓝[>] x, (g y).2 ≠ v) : Thin g I v := by
  intro i mi j mj lt _ _
  have sub : Ioo i j ⊆ I := Ioo_subset_Icc_self.trans (o.out mi mj)
  have n := Ioo_mem_nhdsGT lt
  obtain ⟨x,ne,xm⟩ := ((h.frequently_ne (mem_of_superset n sub)).and_eventually
    (eventually_mem_set.mpr n)).exists
  by_contra! bad
  have a : Ioo i j ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds xm)
  exact change x (sub xm) (mem_of_superset a sub) (bad _ xm) ne
    (mem_of_superset a fun y b => not_not.mpr (bad y b))

theorem Thin.of_subset {g : ℝ → Strip} (h : Thin k I v) (o : OrdConnected I)
    (s : ∀ x ∈ I, (g x).2 = v → (k x).2 = v) : Thin g I v :=
  h.preserve o fun x m _ y n => (n (s x m y)).elim

private theorem dense_gaps {F : Set ℝ} {f : ℝ → ℝ}
    (c : IsCompact F) (d : ContinuousOn f F) (inj : InjOn f F)
    (split : ∀ i ∈ F, ∀ j ∈ F, i < j → ∃ w ∈ Ioo i j, w ∉ F) :
    Dense (f '' F)ᶜ := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp c
  have emb : Topology.IsEmbedding (F.domRestrict f) :=
    ((continuousOn_iff_continuous_domRestrict.mp d).isClosedEmbedding
      (fun i j h => Subtype.ext (inj i.property j.property h))).isEmbedding
  have thin : IsTotallyDisconnected (f '' F) := by
    rw [← range_domRestrict,emb.isTotallyDisconnected_range,totallyDisconnectedSpace_subtype_iff,
      isTotallyDisconnected_iff_lt]
    exact fun x hx y hy lt => (split x hx y hy lt).imp fun _ w => w.symm
  apply dense_iff_exists_between.mpr
  intro a b ab
  by_contra! h
  obtain ⟨x,ax,xb⟩ := exists_between ab
  obtain ⟨y,xy,yb⟩ := exists_between xb
  have sub (z) (az : a < z) (zb : z < b) : z ∈ f '' F := by
    by_contra hz
    exact zb.not_ge (h z hz az)
  obtain ⟨z,n,lo,hi⟩ := isTotallyDisconnected_iff_lt.mp thin x (sub x ax xb)
    y (sub y (ax.trans xy) yb) xy
  exact n (sub z (ax.trans lo) (hi.trans yb))

/-- A symmetric choice works for both missing heights at once. -/
theorem Thin.free (h : Thin k I v) (ci : IsCompact I)
    (c : ContinuousOn k I) (inj : InjOn k I) (z : ℝ) {δ : ℝ} (p : 0 < δ) :
    ∃ r ∈ Ioo 0 δ, ∀ i ∈ I, (k i).2 = v → |(k i).1 - z| ≠ r := by
  let F := {i ∈ I | (k i).2 = v}
  have cf : IsCompact F := ci.of_isClosed_subset
    (c.snd.preimage_isClosed_of_isClosed ci.isClosed (isClosed_singleton (x := v)))
    (fun _ hi => hi.1)
  have sub : F ⊆ I := fun _ hi => hi.1
  have cut : ∀ i ∈ F, ∀ j ∈ F, i < j → ∃ w ∈ Ioo i j, w ∉ F := by
    intro i hi j hj lt
    obtain ⟨w,b,miss⟩ := h i hi.1 j hj.1 lt hi.2 hj.2
    exact ⟨w,b,fun e => miss e.2⟩
  let f := fun i => (k i).1 - z
  have d : ContinuousOn f F := (c.fst.sub continuousOn_const).mono sub
  have a : InjOn f F := by
    intro i hi j hj e
    exact inj hi.1 hj.1 (Prod.ext (sub_left_inj.mp e) (hi.2.trans hj.2.symm))
  have b : InjOn (-f) F := fun _ hi _ hj e => a hi hj (neg_injective e)
  have op := (cf.image_of_continuousOn d).isClosed.isOpen_compl
  have dd := (dense_gaps cf d a cut).inter_of_isOpen_left (dense_gaps cf d.neg b cut) op
  obtain ⟨r,hr,n,m⟩ := dense_iff_inter_open.mp dd _ isOpen_Ioo (nonempty_Ioo.mpr p)
  refine ⟨r,hr,?_⟩
  intro i hi e bad
  rcases le_total 0 (f i) with lo|lo
  · exact n ⟨i,⟨hi,e⟩,(abs_of_nonneg lo).symm.trans bad⟩
  exact m ⟨i,⟨hi,e⟩,(abs_of_nonpos lo).symm.trans bad⟩

theorem Thin.gaps (h : Thin k I v) (ci : IsCompact I) (c : ContinuousOn k I) (inj : InjOn k I) :
    Dense {z | ∀ i ∈ I, (k i).2 = v → (k i).1 ≠ z} := by
  apply dense_iff_exists_between.mpr
  intro a b l
  obtain ⟨r,m,w⟩ := h.free ci c inj a (sub_pos.mpr l)
  refine ⟨a+r,?_,lt_add_of_pos_right _ m.1,by linarith [m.2]⟩
  exact fun i mi e eq => w i mi e (by rw [eq,add_sub_cancel_left,abs_of_pos m.1])

end
end Tame.Stack
end

/-! ## Intrexagon.Sections -/
section

/-!
# Translations and rescalings of horizontal sections

A continuous positive common scale and a continuous vector can depend on
height. The inverse map is approximated at the same time as the map.
-/
namespace Tame.Stack
open PL Turn Function
noncomputable section

def roll : Strip ≃L[ℝ] Strip :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.2.1,p.2.2,p.1)
      invFun := fun p => (p.2.2,p.1,p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem fiber_map (a b : Z → ℝ) (ca : Continuous a) (cb : Continuous b)
    (pos : ∀ u, 0 < a u) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ ∀ p, H p = (a p.2 * p.1 + b p.2,p.2) := by
  exact ⟨_,(Rising.rising_fiberChange a b ca cb pos).made,fun _ => rfl⟩

theorem sections (a : ℝ → ℝ) (b : ℝ → Z) (ca : Continuous a) (cb : Continuous b)
    (pos : ∀ u, 0 < a u) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ ∀ p, H p = (p.1,a p.1 • p.2 + b p.1) := by
  obtain ⟨X,hx,x⟩ := fiber_map (fun v => a v.2) (fun v => (b v.2).1)
    (ca.comp continuous_snd) (cb.fst.comp continuous_snd) (fun v => pos v.2)
  obtain ⟨Y,hy,y⟩ := fiber_map (fun v => a v.1) (fun v => (b v.1).2)
    (ca.comp continuous_fst) (cb.snd.comp continuous_fst) (fun v => pos v.1)
  let R := roll.toHomeomorph
  have r : Made R := (PL.linear roll).made
  refine ⟨(((R.trans X).trans R).trans Y).trans R,
    (((r.trans hx).trans r).trans hy).trans r,?_⟩
  intro p
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Homeomorph.trans_apply,
    Homeomorph.trans_apply,x,y]
  rfl

theorem translate (b : ℝ → Z) (cb : Continuous b) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ ∀ p, H p = (p.1,p.2 + b p.1) := by
  obtain ⟨H,h,e⟩ := sections (fun _ => 1) b continuous_const cb (fun _ => zero_lt_one)
  exact ⟨H,h,fun p => by simpa using e p⟩

end
end Tame.Stack
end

/-! ## Intrexagon.ScaleBox -/
section

/-!
# Recentring and independently rescaling a height window

Use positive scale factors. The resulting change preserves every pairwise
comparison along a common line and sends the prescribed center to zero.
-/
namespace Tame.Stack
open Set Metric Turn
noncomputable section

def WholeBefore (k : ℝ → Strip) (P Q : Set ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ Q, (k i).2 = (k j).2 → (k i).1 ≤ (k j).1

structure ScaleBox (F : Strip ≃ₜ Strip) (x : Strip) (s r : ℝ) : Prop where
  pos : 0 < s
  rad : 0 < r
  appr : PL.Made F
  form : ∀ y, F y = ((y.1 - x.1) / s,r⁻¹ • (y.2 - x.2))

theorem scale_box (x : Strip) {s r : ℝ} (p : 0 < s) (q : 0 < r) :
    ∃ F : Strip ≃ₜ Strip, ScaleBox F x s r := by
  obtain ⟨V,hv,v⟩ := fiber_map (fun _ => s⁻¹) (fun _ => -(x.1/s)) continuous_const
    continuous_const (fun _ => inv_pos.mpr p)
  obtain ⟨W,hw,w⟩ := sections (fun _ => r⁻¹) (fun _ => -(r⁻¹ • x.2)) continuous_const
    continuous_const (fun _ => inv_pos.mpr q)
  refine ⟨V.trans W,p,q,hv.trans hw,fun y => ?_⟩
  rw [Homeomorph.trans_apply,w,v]
  apply Prod.ext
  · change s⁻¹ * y.1 + -(x.1/s) = (y.1-x.1)/s
    rw [sub_div,div_eq_inv_mul y.1,sub_eq_add_neg]
  change r⁻¹ • y.2 + -(r⁻¹ • x.2) = r⁻¹ • (y.2 - x.2)
  rw [smul_sub,sub_eq_add_neg]

namespace ScaleBox
variable {F : Strip ≃ₜ Strip} {x y : Strip} {s r : ℝ}

theorem zero (w : ScaleBox F x s r) : F x = 0 := by
  rw [w.form,sub_self,sub_self,zero_div,smul_zero]
  rfl

theorem vertical (w : ScaleBox F x s r) :
    |(F y).1| < 1 ↔ dist y.1 x.1 < s := by
  rw [w.form,Real.dist_eq]
  change |(y.1-x.1)/s| < 1 ↔ _
  rw [abs_div,abs_of_pos w.pos,div_lt_iff₀ w.pos,one_mul]

theorem inside (w : ScaleBox F x s r) :
    ‖F y‖ < 1 ↔ dist y.1 x.1 < s ∧ dist y.2 x.2 < r := by
  rw [box_open,w.vertical,w.form,dist_eq_norm_sub y.2]
  change _ ∧ ‖r⁻¹ • (y.2-x.2)‖ < 1 ↔ _
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr w.rad).le,
    inv_mul_lt_iff₀ w.rad,mul_one]

theorem closed (w : ScaleBox F x s r) :
    ‖F y‖ ≤ 1 ↔ dist y.1 x.1 ≤ s ∧ dist y.2 x.2 ≤ r := by
  rw [box_closed,disk_mem,w.form,Real.dist_eq,dist_eq_norm_sub y.2]
  change |(y.1-x.1)/s| ≤ 1 ∧ ‖r⁻¹ • (y.2-x.2)‖ ≤ 1 ↔ _
  rw [abs_div,abs_of_pos w.pos,div_le_iff₀ w.pos,one_mul,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr w.rad).le,inv_mul_le_iff₀ w.rad,mul_one]

theorem before (w : ScaleBox F x s r) {k : ℝ → Strip} {P Q : Set ℝ}
    (h : WholeBefore k P Q) : Before (F ∘ k) P Q := by
  intro i hi j hj _ _ eq
  rw [Function.comp_apply,w.form,Function.comp_apply,w.form] at eq ⊢
  change r⁻¹ • ((k i).2-x.2) = r⁻¹ • ((k j).2-x.2) at eq
  have e := sub_left_inj.mp (smul_right_injective Z (inv_ne_zero w.rad.ne') eq)
  exact div_le_div_of_nonneg_right (sub_le_sub (h _ hi _ hj e) (le_refl x.1)) w.pos.le

end ScaleBox
end
end Tame.Stack
end

/-! ## Intrexagon.LocalCylinder -/
section

/-!
# A cylinder that tolerates small ambient changes

Fix a parametrized knot in a product chart before choosing the two cuts.
A thin central fiber gives empty levels for the top and bottom. We choose
the allowable error and the two radii independently of all later motions.
-/
namespace Tame.Stack
open Set Turn Filter Topology Metric Ray
noncomputable section

structure LocalArc (G : Space ≃ₜ Strip) (K : Knot) (L t R : ℝ) : Prop where
  chart : PL.Made G
  lt : L < t
  tr : t < R
  short : R < L + 1
  thin : Thin (trace G K) (Icc L R) (trace G K t).2

variable {G : Space ≃ₜ Strip} {K : Knot} {L t R ε : ℝ}

theorem trace_cont (G : Space ≃ₜ Strip) (K : Knot) : Continuous (trace G K) :=
  G.continuous.comp K.continuous

theorem LocalArc.avoid (a : LocalArc G K L t R) (pos : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧
      (∀ y, dist (G y) (trace G K t) < d → dist y (K.curve t) < ε) ∧
      ∀ u ∈ Icc R (L+1), d ≤ dist (trace G K u) (trace G K t) := by
  let k := trace G K
  have miss : k t ∉ k '' Icc R (L+1) := by
    rintro ⟨u,hu,e⟩
    exact knot_distinct K (a.tr.trans_le hu.1) (hu.2.trans_lt (add_lt_add_left a.lt 1))
      (G.injective e.symm)
  have o := G.isOpenMap _ (isOpen_ball (x := K.curve t) (ε := ε))
  have v : k t ∈ G '' ball (K.curve t) ε := mem_image_of_mem G (mem_ball_self pos)
  obtain ⟨d,h,s⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds v)
    ((isCompact_Icc.image (trace_cont G K)).isClosed.isOpen_compl.mem_nhds miss))
  exact ⟨d,h,fun _ e => G.injective.mem_set_image.mp (s e).1,
    fun _ m => le_of_not_gt fun e => (s e).2 (mem_image_of_mem _ m)⟩

/-- Only displacement in the original chart is bounded.
The inverse has the same displacement bound by bijectivity. -/
def Small (M : Strip ≃ₜ Strip) (δ : ℝ) : Prop := ∀ y, dist (M y) y < δ

namespace Small
variable {M : Strip ≃ₜ Strip} {δ : ℝ}

theorem fst (m : Small M δ) (y : Strip) : dist (M y).1 y.1 < δ :=
  by have h := m y; rw [Prod.dist_eq,max_lt_iff] at h; exact h.1

theorem snd (m : Small M δ) (y : Strip) : dist (M y).2 y.2 < δ :=
  by have h := m y; rw [Prod.dist_eq,max_lt_iff] at h; exact h.2

end Small

/-- Cuts from a neighborhood and a uniformly small change can be chosen
*after* the coordinate system and radii have been fixed. -/
theorem LocalArc.cylinder (a : LocalArc G K L t R) (p : 0 < ε) :
    ∃ s r η : ℝ, 0 < η ∧ ∀ l ∈ Ioo (t-η) t, ∀ u ∈ Ioo t (t+η),
      ∀ M : Strip ≃ₜ Strip, Small M η →
      ∃ F : Strip ≃ₜ Strip, ScaleBox F (M (trace G K t)) s r ∧
        (∀ y, ‖F (M (G y))‖ ≤ 1 → dist y (K.curve t) < ε) ∧
        Window (F ∘ M ∘ trace G K) L l u R := by
  let k := trace G K
  obtain ⟨d,pd,near,far⟩ := a.avoid p
  have ck := trace_cont G K
  obtain ⟨s,⟨ps,sd⟩,miss⟩ := a.thin.free isCompact_Icc ck.continuousOn
    (trace_inj G K a.short) (k t).1 pd
  -- The excluded pair records the cap height and zero distance from the axis.
  let sides := fun i => (dist (k i).1 (k t).1, dist (k i).2 (k t).2)
  have closed := (isCompact_Icc (a := L) (b := R) |>.image
    (show Continuous sides from (ck.fst.dist continuous_const).prodMk
      (ck.snd.dist continuous_const))).isClosed
  have empty : (s,0) ∉ sides '' Icc L R := by
    rintro ⟨i,m,e⟩
    have h : dist (k i).1 (k t).1 = s := congrArg Prod.fst e
    exact miss i m (dist_eq_zero.mp (congrArg Prod.snd e)) ((Real.dist_eq ..).symm.trans h)
  obtain ⟨c,pc,gap⟩ := Metric.isOpen_iff.mp closed.isOpen_compl (s,0) empty
  obtain ⟨r,pr,sr⟩ := exists_between (lt_min ps (lt_min (sub_pos.mpr sd) (half_pos pc)))
  obtain ⟨rs,rd,rc⟩ : r < s ∧ r < d-s ∧ r < c/2 := by simpa only [lt_min_iff] using sr
  obtain ⟨b,pb,ct⟩ := Metric.continuousAt_iff.mp (ck.continuousAt (x := t)) _ (half_pos pr)
  obtain ⟨η,hη,w⟩ := exists_between (lt_min (lt_min (half_pos (half_pos pr)) pb)
    (lt_min (sub_pos.mpr a.lt) (sub_pos.mpr a.tr)))
  obtain ⟨⟨er,eb⟩,el,eu⟩ : (η < r/2/2 ∧ η < b) ∧ η < t-L ∧ η < R-t := by
    simpa only [lt_min_iff] using w
  refine ⟨s,r,η,hη,?_⟩
  rintro l ⟨ll,lt⟩ u ⟨tu,uu⟩ M m
  obtain ⟨F,box⟩ := scale_box (M (k t)) ps pr
  have hh := (add_lt_add er er).trans_eq (add_halves (r/2))
  have delta (x : Strip) : dist (dist (M x) (M (k t))) (dist x (k t)) < r/2 :=
    (dist_dist_dist_le ..).trans_lt ((add_lt_add (m x) (m _)).trans hh)
  have bound {x y a b : ℝ} (h : dist x y < a) (le : x ≤ b) : y < a+b := by
    rw [dist_comm,Real.dist_eq] at h
    exact (sub_lt_iff_lt_add.mp (lt_of_le_of_lt (le_abs_self _) h)).trans_le (add_le_add le_rfl le)
  have close (x : Strip) (h : ‖F (M x)‖ ≤ 1) : dist x (k t) < d := by
    have ⟨v,j⟩ := box.closed.mp h
    have bnd : dist (M x) (M (k t)) ≤ s := by rw [Prod.dist_eq]; exact max_le v (j.trans rs.le)
    exact (bound (delta x) bnd).trans
      (lt_sub_iff_add_lt.mp ((half_lt_self pr).trans rd))
  refine ⟨F,box,fun y hy => near y (close _ hy),(lt_sub_comm.mp el).trans ll,
    lt.trans tu,uu.trans (lt_sub_iff_add_lt'.mp eu),a.short,?_,?_,?_⟩
  · intro i hi
    have ip : i ∈ ball t b := by
      rw [Real.ball_eq_Ioo]
      exact ⟨((sub_lt_sub_left eb t).trans ll).trans_le hi.1,hi.2.trans_lt
        (uu.trans (add_lt_add_right eb t))⟩
    have sm : dist (M (k i)) (M (k t)) < r :=
      (bound (a := r/2) (by rw [dist_comm]; exact delta (k i)) (ct ip).le).trans_eq
        (add_halves _)
    rw [Prod.dist_eq,max_lt_iff] at sm
    exact box.inside.mpr ⟨sm.1.trans rs,sm.2⟩
  · intro i hi norm
    have ⟨v,j⟩ := box.closed.mp norm
    apply box.vertical.mpr
    apply v.lt_of_ne
    intro eq
    apply gap _ (mem_image_of_mem sides hi)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    have z : r+r < c := (add_lt_add rc rc).trans_eq (add_halves _)
    have lt := hh.trans (half_lt_self pr)
    rw [← eq]
    constructor
    · rw [dist_comm]
      exact (dist_dist_dist_le ..).trans_lt
        (((add_lt_add (m.fst (k i)) (m.fst (k t))).trans lt).trans ((lt_add_of_pos_right _ pr).trans z))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact (dist_triangle4_left (M (k i)).2 (M (k t)).2 (k i).2 (k t).2).trans_lt
      ((add_lt_add_of_le_of_lt j ((add_lt_add (m.snd _) (m.snd _)).trans lt)).trans z)
  · intro i hi
    exact lt_of_not_ge fun h => (far i hi).not_gt (close _ h)

end
end Tame.Stack
end

/-! ## Intrexagon.ColumnLimit -/
section

/-!
# Limits of motions with shrinking horizontal supports

A limit agrees locally with a finite stage everywhere off its final
central fiber. On the central fiber we will separately prohibit the
appearance of any new visit.
-/
namespace Tame.Stack
open Set Filter Topology Metric Turn
noncomputable section
variable {M : Strip ≃ₜ Strip} {u v : Z} {r s : ℝ} {f g : ℝ → Strip} {I : Set ℝ}

def wall (u : Z) (r : ℝ) : Set Strip := Prod.snd ⁻¹' (ball u r)ᶜ

theorem wall_closed (u : Z) (r : ℝ) : IsClosed (wall u r) :=
  isOpen_ball.isClosed_compl.preimage continuous_snd

theorem wall_invariant (h : EqOn M id (wall u r)) (x : Strip) :
    (M x).2 ∈ ball u r ↔ x.2 ∈ ball u r := by
  constructor
  · intro a
    by_contra k
    rw [show M x = x from h k] at a
    exact k a
  intro b
  by_contra j
  have w : M x = x := M.injective (h (show M x ∈ wall u r from j))
  exact j (by rwa [w])

theorem wall_small (h : EqOn M id (wall u r)) (m : ∀ x, (M x).1 = x.1)
    (p : 0 < r) : Small M (r+r) := by
  intro x
  by_cases k : x.2 ∈ ball u r
  · rw [Prod.dist_eq,m,dist_self,max_lt_iff]
    have a := mem_ball.mp ((wall_invariant h x).mpr k)
    have b := mem_ball.mp k
    exact ⟨add_pos p p,(dist_triangle_right _ _ _).trans_lt (add_lt_add a b)⟩
  rw [show M x = x from h k,dist_self]
  exact add_pos p p

variable {A : ℕ → Strip ≃ₜ Strip}

/-- Both the prescribed visits and the exterior of each shrinking disk
are stationary once the corresponding stage has been reached. -/
theorem fixed_limit (l : Tendsto (fun n => PL.pair (A n)) atTop (𝓝 (PL.pair M)))
    {x : Strip} {n : ℕ} (h : ∀ j ≥ n, A j x = A n x → A (j+1) x = A j x) :
    M x = A n x := by
  apply tendsto_nhds_unique (PL.eval_limit l x)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with j m
  induction j,m using Nat.le_induction with
  | base => rfl
  | succ j m ih => exact ih.trans (h j m ih.symm).symm

end
end Tame.Stack

namespace Tame.Level
open Set Filter Topology Metric Turn Stack
noncomputable section
variable {M N : Strip ≃ₜ Strip} {u : Z} {δ ε : ℝ}
def OutsideAgree (M N : Strip ≃ₜ Strip) (u : Z) (ε : ℝ) :=
  EqOn M N (M ⁻¹' wall u ε)

theorem OutsideAgree.symm (a : OutsideAgree M N u ε) : OutsideAgree N M u ε := by
  intro x w
  have p : M (M.symm (N x)) ∈ wall u ε := by rw [M.apply_symm_apply]; exact w
  have e := N.injective ((a p).symm.trans (M.apply_symm_apply _))
  exact (M.apply_symm_apply (N x)).symm.trans (congrArg M e)

theorem OutsideAgree.mono (a : OutsideAgree M N u ε) (e : ε ≤ δ) : OutsideAgree M N u δ :=
  fun _ v => a (fun l => v (ball_subset_ball e l))

theorem OutsideAgree.local (a : OutsideAgree M N u ε) (x : Strip)
    (v : ε < dist (M x).2 u) : M =ᶠ[𝓝 x] N := by
  filter_upwards [(M.continuous.snd.dist (continuous_const (y := u))).continuousAt.eventually
    (lt_mem_nhds v)] with y h using a (not_lt.mpr h.le)

theorem OutsideAgree.settles {A : ℕ → Strip ≃ₜ Strip} {d : ℕ → ℝ}
    (h : ∀ n, OutsideAgree M (A n) u (d n)) (t : Tendsto d atTop (𝓝 0)) :
    PL.Settles A M := by
  intro D o b
  obtain ⟨_,⟨x,q,rfl⟩,e⟩ := off_column (M.isOpenMap _ o) (b.image M) u
  obtain ⟨ε,p,m⟩ := exists_between (dist_pos.mpr e)
  have w : IsOpen {y | ε < dist (M y).2 u} :=
    isOpen_lt continuous_const (M.continuous.snd.dist continuous_const)
  refine ⟨_,inter_subset_left,o.inter w,⟨x,q,m⟩,?_⟩
  filter_upwards [t.eventually (gt_mem_nhds p)] with n l y z
  exact (h n (not_lt.mpr (l.le.trans (le_of_lt z.2)))).symm

end
end Tame.Level
end

/-! ## Intrexagon.RiseBounded -/
section

/-!
# Bounded changes of one coordinate

Only continuity of the displacement, a bound and strict increase
on the changed fibers are needed. The inverse is continuous by
the same monotone level argument used for the ray cutoff and the balancing equation.
-/
namespace Tame.Flow
open Set Filter Topology PL Turn Stack
noncomputable section

theorem rising_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {a : (ℝ × V) → ℝ} (c : Continuous a)
    {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (rise : ∀ x y : (ℝ × V), x.2 = y.2 → x.1 < y.1 → x.1 + a x < y.1 + a y) :
    ∃ F : (ℝ × V) ≃ₜ (ℝ × V), Made F ∧ ∀ x, F x = (x.1 + a x,x.2) := by
  let f (x : (ℝ × V)) : (ℝ × V) := (x.1+a x,x.2)
  have cf : Continuous f := (continuous_fst.add c).prodMk continuous_snd
  let G (x : ℝ × V) (t : ℝ) := (f (t,x.2)).1
  have cg : Continuous G.uncurry := (cf.comp (continuous_snd.prodMk continuous_fst.snd)).fst
  have mono (x) : StrictMono (G x) := fun _ _ h => rise _ _ rfl h
  have bounds (x) : ∃ r s, G x r ≤ x.1 ∧ x.1 ≤ G x s := by
    refine ⟨x.1-M,x.1+M,?_,?_⟩
    · exact (add_le_add_right (abs_le.mp (bd (x.1-M,x.2))).2 _).trans_eq (sub_add_cancel _ _)
    · exact (add_neg_cancel_right x.1 M).symm.trans_le
        (add_le_add_right (abs_le.mp (bd (x.1+M,x.2))).1 _)
  obtain ⟨t,ct,eq⟩ := Vertical.continuous_crossing cg continuous_fst
    (fun x => (mono x).monotone) bounds
    (fun x _ _ a b lt => (mono x lt).ne (a.trans b.symm))
  let F : (ℝ × V) ≃ₜ (ℝ × V) :=
    { toFun := f
      invFun := fun x => (t x,x.2)
      left_inv := fun x => Prod.ext ((eq (f x) x.1).mp rfl).symm rfl
      right_inv := fun x => Prod.ext ((eq x (t x)).mpr rfl) rfl
      continuous_toFun := cf
      continuous_invFun := ct.prodMk continuous_snd }
  have r : Rising F := ⟨fun _ => rfl,rise⟩
  exact ⟨F,r.made,fun _ => rfl⟩

/-- Move by half the remaining distance, stopping at the prescribed boundary. -/
def halfMargin (r d : ℝ) := max 0 ((r-d)/2)

theorem halfMargin_le {r d : ℝ} (p : 0 ≤ r) (h : 0 ≤ d) : halfMargin r d ≤ r :=
  max_le p ((div_le_div_of_nonneg_right (sub_le_self _ h) zero_le_two).trans (half_le_self p))

theorem halfMargin_pos {r d : ℝ} : 0 < halfMargin r d ↔ d < r := by
  rw [halfMargin,lt_max_iff,or_iff_right (lt_irrefl _),div_pos_iff_of_pos_right two_pos,sub_pos]

theorem halfMargin_lip {V : Type*} [PseudoMetricSpace V] {x y : ℝ × V} {a b : ℝ} (r : ℝ)
    (e : x.2 = y.2) (l : x.1 < y.1) (d : |a-b| ≤ dist x y) :
    |halfMargin r a - halfMargin r b| < y.1-x.1 := by
  rw [Prod.dist_eq,e,dist_self,max_eq_left dist_nonneg,dist_comm,Real.dist_eq,
      abs_of_pos (sub_pos.mpr l)] at d
  rw [halfMargin,halfMargin,max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans_lt
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2),abs_sub_comm b a]
  exact (div_le_div_of_nonneg_right d zero_le_two).trans_lt (div_lt_self (sub_pos.mpr l) one_lt_two)

theorem add_step {x y a b : ℝ} (h : a-b < y-x) : x+a < y+b := by
  rwa [← sub_lt_iff_lt_add,add_sub_assoc,← lt_sub_iff_add_lt']

/-- Allow the first coordinate to move by at most the radius on its fiber. -/
def clipped (r z : ℝ) := max (-r) (min r z)

theorem clip_of_small {r z : ℝ} (h : |z| ≤ r) : clipped r z = z := by
  rw [clipped,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem clip_at_zero (z : ℝ) : clipped 0 z = 0 := by
  rw [clipped,neg_zero,max_eq_left (min_le_left _ _)]

theorem clip_bounds {r : ℝ} (h : 0 ≤ r) (z : ℝ) :
    |clipped r z| ≤ r ∧ |clipped r z| ≤ |z| := by
  change |max (-r) (min r z)| ≤ r ∧ |max (-r) (min r z)| ≤ |z|
  have u := neg_nonpos.mpr h
  refine ⟨abs_le.mpr ⟨le_max_left ..,max_le (u.trans h) (min_le_left ..)⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · exact le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg z)).trans h) (neg_abs_le z))
  exact max_le (u.trans (abs_nonneg z)) ((min_le_right ..).trans (le_abs_self z))

/-- The upper and lower envelopes move strictly upwards on every fiber,
so clipping a strictly increasing map between them preserves strict increase. -/
theorem clipped_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {w g : ℝ × V → ℝ} {r : ℝ}
    (cw : Continuous w) (bd : ∀ x, w x ∈ Icc 0 r)
    (lip : ∀ x y, x.2 = y.2 → x.1 < y.1 → |w x-w y| < y.1-x.1)
    (cg : Continuous g) (inc : ∀ x y, x.2 = y.2 → x.1 < y.1 → g x < g y) :
    ∃ F : (ℝ × V) ≃ₜ (ℝ × V), Made F ∧
      ∀ x, F x = (x.1 + clipped (w x) (g x - x.1),x.2) := by
  apply rising_product (cw.neg.max (cw.min (cg.sub continuous_fst)))
    (fun x => (clip_bounds (bd x).1 _).1.trans (bd x).2)
  intro x y e l
  have h := lip x y e l
  simp only [Pi.neg_apply,Pi.sub_apply]
  rw [add_max,add_max,add_min,add_min,add_sub_cancel,add_sub_cancel]
  refine max_lt_max (add_step ?_) (min_lt_min (add_step ((le_abs_self _).trans_lt h)) (inc x y e l))
  rw [neg_sub_neg]
  exact (le_abs_self _).trans_lt ((abs_sub_comm _ _).trans_lt h)

theorem rising_map {a : Strip → ℝ} (c : Continuous a)
    {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (rise : ∀ x y : Strip, x.2 = y.2 → x.1 < y.1 → x.1 + a x < y.1 + a y) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ x, F x = (x.1 + a x,x.2) :=
  rising_product c bd rise

theorem horizontal_x {a : Strip → ℝ} (c : Continuous a) {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (inc : ∀ x y : Strip, x.1 = y.1 → x.2.2 = y.2.2 → x.2.1 < y.2.1 →
      x.2.1 + a x < y.2.1 + a y) :
    ∃ X : Strip ≃ₜ Strip, Made X ∧ ∀ x, X x = (x.1,x.2.1 + a x,x.2.2) := by
  let T := roll.toHomeomorph
  have t : Made T := (PL.linear roll).made
  obtain ⟨G,g,e⟩ := rising_map (c.comp T.symm.continuous) (fun x => bd (T.symm x))
    (fun x y same lt => inc (T.symm x) (T.symm y) (congrArg Prod.snd same)
      (congrArg Prod.fst same) lt)
  refine ⟨(T.trans G).trans T.symm,(t.trans g).trans t.symm,?_⟩
  intro x
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,e,Function.comp_apply,
    Homeomorph.symm_apply_apply]
  rfl

theorem horizontal_y {a : Strip → ℝ} (c : Continuous a) {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (inc : ∀ x y : Strip, x.1 = y.1 → x.2.1 = y.2.1 → x.2.2 < y.2.2 →
      x.2.2 + a x < y.2.2 + a y) :
    ∃ X : Strip ≃ₜ Strip, Made X ∧ ∀ x, X x = (x.1,x.2.1,x.2.2 + a x) := by
  let T := roll.toHomeomorph
  have t : Made T := (PL.linear roll).made
  obtain ⟨G,g,e⟩ := rising_map (c.comp T.continuous) (fun x => bd (T x))
    (fun x y same lt => inc (T x) (T y) (show x.2.1 = y.2.1 by rw [same])
      (show x.2.2 = y.2.2 by rw [same]) lt)
  refine ⟨(T.symm.trans G).trans T,(t.symm.trans g).trans t,?_⟩
  intro x
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,e,Function.comp_apply,
    Homeomorph.apply_symm_apply]
  rfl

end
end Tame.Flow
end

/-! ## Intrexagon.HorizontalLip -/
section

/-!
# Horizontal perturbations by two successive coordinate changes

A contraction bound is needed only along each horizontal plane. The
second displacement is evaluated at the inverse of the first shear.
-/
namespace Tame.Flow
open Set Filter Topology PL Turn Stack
noncomputable section

theorem drift_lt {x y a b : ℝ} (lt : x < y) (bd : 2 * dist a b ≤ dist x y) :
    x + a < y + b := by
  rw [← sub_lt_iff_lt_add,add_sub_assoc,← lt_sub_iff_add_lt']
  rw [Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr lt),neg_sub,mul_comm,← le_div_iff₀ zero_lt_two] at bd
  exact ((le_abs_self _).trans bd).trans_lt (div_lt_self (sub_pos.mpr lt) one_lt_two)

/-- The first coordinate is increasing on each level set of the second.
After that change the second is increasing on each new first-coordinate fiber. -/
theorem drift_pair {x y a b : Z} (h : 2 * dist a b ≤ dist x y) :
    (x.2 = y.2 → x.1 < y.1 → x.1 + a.1 < y.1 + b.1) ∧
    (x.1 + a.1 = y.1 + b.1 → x.2 < y.2 → x.2 + a.2 < y.2 + b.2) := by
  rw [Prod.dist_eq (x := a),mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    max_le_iff,Prod.dist_eq] at h
  constructor
  · intro eq lt
    apply drift_lt lt
    simpa only [eq,dist_self,max_eq_left dist_nonneg] using h.1
  intro eq lt
  have m : dist x.1 y.1 ≤ dist x.2 y.2 := by
    by_contra! g
    have z : dist x.1 y.1 = dist a.1 b.1 := by
      rw [Real.dist_eq,Real.dist_eq,abs_sub_comm a.1,
        sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))]
    rw [max_eq_left g.le,← z,two_mul] at h
    exact (lt_add_of_pos_left _ (dist_nonneg.trans_lt g)).not_ge h.1
  exact drift_lt lt (h.2.trans_eq (max_eq_right m))

theorem horizontal_map {w : Strip → Z} (c : Continuous w)
    {M : ℝ} (bd : ∀ x, ‖w x‖ ≤ M)
    (lip : ∀ x y : Strip, x.1 = y.1 → 2 * dist (w x) (w y) ≤ dist x.2 y.2) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ ∀ x, H x = (x.1,x.2+w x) := by
  have b (x) : |(w x).1| ≤ M ∧ |(w x).2| ≤ M := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using bd x
  obtain ⟨X,a,h⟩ := horizontal_x c.fst (fun x => (b x).1)
    (fun x y e => (drift_pair (lip x y e)).1)
  have step' (x y : Strip) (e : x.1 = y.1) (q : x.2.1 = y.2.1) (lt : x.2.2 < y.2.2) :
      x.2.2 + (w (X.symm x)).2 < y.2.2 + (w (X.symm y)).2 := by
    obtain ⟨u,rfl⟩ := X.surjective x
    obtain ⟨v,rfl⟩ := X.surjective y
    rw [X.symm_apply_apply,X.symm_apply_apply]
    rw [h,h] at e q lt ⊢
    exact (drift_pair (lip u v e)).2 q lt
  obtain ⟨Y,d,k⟩ := horizontal_y (c.snd.comp X.symm.continuous)
    (fun x => (b (X.symm x)).2) step'
  refine ⟨X.trans Y,a.trans d,?_⟩
  intro x
  rw [Homeomorph.trans_apply,k,Function.comp_apply,X.symm_apply_apply,h]
  rfl

end
end Tame.Flow
end

/-! ## Intrexagon.Descent -/
section

/-!
# A continuous vertical descent which clears the common fibers

Compactness of the set of height differences and the roof lemma
supply the displacement. No differentiability is needed.
-/
namespace Tame.Flow
open Set Filter Topology PL Turn Stack
noncomputable section

def OrderedAt (A B : Set Strip) (u : Z) :=
  ∀ a ∈ A, ∀ b ∈ B, a.2 = u → b.2 = u → a.1 ≤ b.1

structure Speed (A B : Set Strip) (u : Z) where
  v : Z → ℝ
  M : ℝ
  pos : 0 < M
  cont : Continuous v
  nn : ∀ p, 0 ≤ v p
  bd : ∀ p, v p ≤ M
  zero : v u = 0
  good : ∀ a ∈ A, ∀ b ∈ B, a.2 = b.2 → a.2 ≠ u → a.1 - b.1 < v a.2

variable {A B : Set Strip} {u : Z}

theorem speed_exists (ca : IsCompact A) (cb : IsCompact B)
    (h : OrderedAt A B u) : Nonempty (Speed A B u) := by
  let D := (A ×ˢ B) ∩ {w : Strip × Strip | w.1.2 = w.2.2}
  let f (w : Strip × Strip) : Strip := (w.1.1-w.2.1,w.1.2)
  let S := insert ((0:ℝ),u) (f '' D)
  have cd : IsCompact D := (ca.prod cb).inter_right
    (isClosed_eq continuous_fst.snd continuous_snd.snd)
  have cf : Continuous f := (continuous_fst.fst.sub continuous_snd.fst).prodMk continuous_fst.snd
  have cs : IsCompact S := (cd.image cf).insert _
  have under : Under S {(0,u)} := by
    rintro x (rfl|⟨⟨a,b⟩,⟨⟨ha,hb⟩,e⟩,rfl⟩) _ rfl eq
    · exact le_rfl
    change a.1 - b.1 ≤ 0
    exact sub_nonpos.mpr (h a ha b hb eq (Eq.trans (Eq.symm e) eq))
  obtain ⟨r,c,R⟩ := pair cs isCompact_singleton (insert_nonempty _ _) (singleton_nonempty _) under
  have ru : r u = 0 := R.touch (mem_insert _ _) rfl
  obtain ⟨N,bd⟩ := (cs.image continuous_fst).bddAbove
  have nz : 0 ≤ N := bd (mem_image_of_mem Prod.fst (show ((0:ℝ),u) ∈ S from mem_insert _ _))
  let M := N+1
  have pos : 0 < M := by unfold M; linarith
  refine ⟨fun p => min M (max 0 (r p)),M,pos,continuous_const.min (continuous_const.max c),
    fun _ => le_min pos.le (le_max_left _ _),fun _ => min_le_left _ _,?_,?_⟩
  · rw [ru,max_self,min_eq_right pos.le]
  intro a ha b hb e ne
  have m : (a.1-b.1,a.2) ∈ S := Or.inr ⟨(a,b),⟨⟨ha,hb⟩,e⟩,rfl⟩
  have n : (a.1-b.1,a.2) ∉ ({(0,u)} : Set Strip) :=
    fun eq => ne (congrArg Prod.snd (mem_singleton_iff.mp eq))
  have le : a.1-b.1 ≤ N := bd (mem_image_of_mem Prod.fst m)
  exact lt_min (le.trans_lt (lt_add_one _)) ((R.lt_left m n).trans_le (le_max_right _ _))

namespace Speed

variable (d : Speed A B u)

def fall (a : Strip) (s : ℝ) : Strip := (a.1-s*d.v a.2,a.2)

theorem fall_cont : Continuous (fun x : Strip × ℝ => d.fall x.1 x.2) :=
  (continuous_fst.fst.sub (continuous_snd.mul (d.cont.comp continuous_fst.snd))).prodMk
    continuous_fst.snd

theorem end_order (h : OrderedAt A B u) : Under ((fun a => d.fall a 1) '' A) B := by
  rintro _ ⟨a,ha,rfl⟩ b hb e
  change a.2 = b.2 at e
  change a.1-1*d.v a.2 ≤ b.1
  rw [one_mul]
  by_cases p : a.2 = u
  · rw [p,d.zero,sub_zero]
    exact h a ha b hb p (e.symm.trans p)
  linarith [d.good a ha b hb e p]

end Speed
end
end Tame.Flow
end

/-! ## Intrexagon.Buffer -/
section

/-!
# Disjoint supports around separated groups

Distances are capped at one so an empty competing set causes no
exception. No finiteness, uniform separation or local finiteness is
required of the family.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

variable {X : Type*} [MetricSpace X] {S T : Set X} {x y : X}

open Classical in
def buffer (S : Set X) (x : X) : ℝ := if S.Nonempty then min 1 (infDist x S) else 1

theorem buffer_nn (S : Set X) (x : X) : 0 ≤ buffer S x := by
  unfold buffer
  split
  · exact le_min zero_le_one infDist_nonneg
  exact zero_le_one

theorem buffer_le (S : Set X) (x : X) : buffer S x ≤ 1 := by
  unfold buffer
  split
  · exact min_le_left _ _
  exact le_rfl

theorem buffer_mem (h : y ∈ S) (x : X) : buffer S x ≤ dist x y := by
  rw [buffer,ite_eq_left (show S.Nonempty from ⟨y,h⟩)]
  exact (min_le_right _ _).trans (infDist_le_dist_of_mem h)

theorem buffer_eq (h : x ∈ S) : buffer S x = 0 :=
  le_antisymm ((buffer_mem h _).trans_eq (dist_self _)) (buffer_nn _ _)

theorem buffer_pos (h : x ∉ closure S) : 0 < buffer S x := by
  unfold buffer
  split
  · rename_i s
    exact lt_min zero_lt_one ((infDist_pos_iff_notMem_closure s).mp h)
  exact zero_lt_one

theorem buffer_anti (a : S ⊆ T) (x : X) : buffer T x ≤ buffer S x := by
  by_cases h : S.Nonempty
  · rw [buffer,ite_eq_left (h.mono a),buffer,ite_eq_left h]
    exact min_le_min le_rfl (infDist_le_infDist_of_subset a h)
  simp only [buffer,h,↓reduceIte]
  change buffer T x ≤ 1
  exact buffer_le T x

theorem buffer_lip (S : Set X) (x y : X) : |buffer S x - buffer S y| ≤ dist x y := by
  unfold buffer
  split
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (lipschitz_infDist_pt S).dist_le_mul x y
  simp

theorem buffer_cont (S : Set X) : Continuous (buffer S) := by
  apply LipschitzWith.continuous (K := 1)
  exact LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using buffer_lip S x y

variable {ι : Type*} (D : ι → Set X)

def pocket (i : ι) : Set X :=
  {x | buffer (D i) x < buffer ((⋃ j, D j) \ D i) x}

theorem pocket_open (i : ι) : IsOpen (pocket D i) :=
  isOpen_lt (buffer_cont _) (buffer_cont _)

theorem pocket_mem {i : ι} (h : x ∈ D i) (sep : x ∉ closure ((⋃ j, D j) \ D i)) :
    x ∈ pocket D i := by
  change buffer _ _ < _
  rw [buffer_eq h]
  exact buffer_pos sep

theorem pocket_unique (disj : Pairwise (Disjoint on D)) {i j : ι}
    (hi : x ∈ pocket D i) (hj : x ∈ pocket D j) : i = j := by
  by_contra ne
  have a : D j ⊆ (⋃ k, D k) \ D i :=
    fun _ e => ⟨mem_iUnion.mpr ⟨j,e⟩,fun b => disjoint_left.mp (disj ne) b e⟩
  have b : D i ⊆ (⋃ k, D k) \ D j :=
    fun _ e => ⟨mem_iUnion.mpr ⟨i,e⟩,fun d => disjoint_left.mp (disj ne) e d⟩
  exact (lt_of_lt_of_le hi (buffer_anti a x)).not_ge (le_of_lt (lt_of_lt_of_le hj (buffer_anti b x)))

end
end Tame.Flow
end

/-! ## Intrexagon.Pulse -/
section

/-!
# Selecting a direction with a quantitative margin

Each component group has a unit vector and a set of forbidden step
lengths depending on position. In the region of a single group use
the smaller of the distances to its boundary and the forbidden set.
The resulting vector field is globally Lipschitz, even at accumulation
points of infinitely many groups.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

variable {X ι : Type*} [MetricSpace X]

structure Patches (X ι : Type*) [MetricSpace X] where
  D : ι → Set X
  n : ι → Z
  F : ι → Set (X × ℝ)
  unit : ∀ i, ‖n i‖ = 1
  disj : Pairwise (Disjoint on D)
  sep : ∀ i x, x ∈ D i → x ∉ closure ((⋃ j, D j) \ D i)
  free : ∀ i x, x ∈ D i → (x,0) ∉ closure (F i)

namespace Patches
variable (P : Patches X ι) {i : ι} {x y : X}

def amp (i : ι) (x : X) : ℝ :=
  min (buffer (pocket P.D i)ᶜ x) (buffer (P.F i) (x,0))

theorem nn (i : ι) (x : X) : 0 ≤ P.amp i x :=
  le_min (buffer_nn _ _) (buffer_nn _ _)

theorem one (i : ι) (x : X) : P.amp i x ≤ 1 :=
  (min_le_left _ _).trans (buffer_le _ _)

theorem positive (h : x ∈ P.D i) : 0 < P.amp i x := by
  have m := pocket_mem P.D h (P.sep _ _ h)
  have miss : x ∉ closure (pocket P.D i)ᶜ := by
    rw [(pocket_open P.D i).isClosed_compl.closure_eq]
    exact fun e => e m
  exact lt_min (buffer_pos miss) (buffer_pos (P.free _ _ h))

theorem lip (i : ι) (x y : X) : |P.amp i x - P.amp i y| ≤ dist x y := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (buffer_lip _ _ _) ?_)
  simpa only [dist_prod_same_right] using buffer_lip (P.F i) (x,0) (y,0)

theorem avoids (i : ι) (x : X) {a : ℝ} (h : 0 ≤ a) (l : a < P.amp i x) :
    (x,a) ∉ P.F i := by
  intro m
  have q := buffer_mem m (x,0)
  rw [dist_prod_same_left,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg h] at q
  exact l.not_ge ((min_le_right _ _).trans q)

open Classical in
def vec (x : X) : Z :=
  if h : ∃ i, x ∈ pocket P.D i then P.amp h.choose x • P.n h.choose else 0

theorem inside (h : x ∈ pocket P.D i) : P.vec x = P.amp i x • P.n i := by
  unfold vec
  split
  · rename_i e
    rw [pocket_unique P.D P.disj e.choose_spec h]
  · rename_i e
    exact (e ⟨i,h⟩).elim

theorem cases_vec (x : X) : P.vec x = 0 ∨ ∃ i, x ∈ pocket P.D i ∧ P.vec x = P.amp i x • P.n i := by
  by_cases h : ∃ i, x ∈ pocket P.D i
  · obtain ⟨i,hi⟩ := h
    exact Or.inr ⟨i,hi,P.inside hi⟩
  exact Or.inl (by simp [vec,h])

theorem size (i : ι) (x : X) : ‖P.amp i x • P.n i‖ = P.amp i x := by
  rw [norm_smul,P.unit,Real.norm_eq_abs,abs_of_nonneg (P.nn _ _),mul_one]

theorem bound (x : X) : ‖P.vec x‖ ≤ 1 := by
  rcases P.cases_vec x with h|⟨i,_,e⟩
  · simp [h]
  rw [e,P.size]
  exact P.one _ _

theorem nonzero (h : x ∈ P.D i) : P.vec x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [P.inside (pocket_mem P.D h (P.sep _ _ h)),P.size]
  exact P.positive h

theorem apart (h : ∀ i, x ∈ pocket P.D i → y ∉ pocket P.D i) : ‖P.vec x‖ ≤ dist x y := by
  rcases P.cases_vec x with z|⟨i,hi,e⟩
  · rw [z,norm_zero]; exact dist_nonneg
  rw [e,P.size]
  exact (min_le_left _ _).trans (buffer_mem (mem_compl (h _ hi)) x)

theorem vector_lip (x y : X) : dist (P.vec x) (P.vec y) ≤ 2 * dist x y := by
  by_cases a : ∃ i, x ∈ pocket P.D i ∧ y ∈ pocket P.D i
  · obtain ⟨i,hi,hj⟩ := a
    rw [P.inside hi,P.inside hj,dist_eq_norm,← sub_smul,norm_smul,P.unit,
      Real.norm_eq_abs,mul_one]
    exact (P.lip i x y).trans (by rw [two_mul]; exact le_add_of_nonneg_right dist_nonneg)
  push Not at a
  have u := P.apart a
  have v := P.apart (x := y) (y := x) (fun i hi hj => a i hj hi)
  rw [dist_comm y x] at v
  rw [two_mul]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add u v)

theorem cont : Continuous P.vec := by
  apply LipschitzWith.continuous (K := 2)
  exact LipschitzWith.of_dist_le_mul fun x y => by simpa using P.vector_lip x y

end Patches
end
end Tame.Flow
end

/-! ## Intrexagon.WeightedPulse -/
section

/-!
# A horizontal field with controlled time dependence near one line

The coefficient of the time difference in the Lipschitz estimate
vanishes at the fixed line. This permits the time parameter to
oscillate between zero and one on shrinking annuli.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

abbrev Event := Strip × ℝ

def radius (u p : Z) := min 1 (dist p u)

theorem radius_nn (u p : Z) : 0 ≤ radius u p := le_min zero_le_one dist_nonneg
theorem radius_bd (u p : Z) : radius u p ≤ 1 := min_le_left _ _
theorem radius_zero (u : Z) : radius u u = 0 := by simp [radius]
theorem radius_pos {p u : Z} (h : p ≠ u) : 0 < radius u p :=
  lt_min zero_lt_one (dist_pos.mpr h)
theorem radius_cont (u : Z) : Continuous (radius u) :=
  continuous_const.min (continuous_id.dist continuous_const)
theorem radius_lip (u p q : Z) : |radius u p - radius u q| ≤ dist p q :=
  (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (by simp) (abs_dist_sub_le p q u))

namespace Patches
variable {ι : Type*} (P : Patches Event ι) (u : Z)

def drift (x : Event) := (1/100 : ℝ) • radius u x.1.2 • P.vec x

theorem drift_cont : Continuous (P.drift u) :=
  (continuous_const (y := (1/100:ℝ))).smul (((radius_cont u).comp continuous_fst.snd).smul P.cont)

theorem drift_small (x : Event) : ‖P.drift u x‖ ≤ 1 := by
  rw [drift,norm_smul,norm_smul,Real.norm_of_nonneg (radius_nn u _),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100)]
  exact (mul_le_of_le_one_left (mul_nonneg (radius_nn _ _) (norm_nonneg _))
    (by norm_num : (1/100:ℝ) ≤ 1)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (radius_bd _ _)).trans (P.bound x))

theorem drift_lip (x y : Event) :
    20 * dist (P.drift u x) (P.drift u y) ≤
      dist x.1 y.1 + radius u y.1.2 * dist x.2 y.2 := by
  have d : dist x.1.2 y.1.2 ≤ dist x.1 y.1 := by rw [Prod.dist_eq (x := x.1)]; exact le_max_right _ _
  have a : dist (radius u x.1.2 • P.vec x) (radius u y.1.2 • P.vec x) ≤ dist x.1 y.1 := by
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (P.bound x)).trans ((radius_lip _ _ _).trans d)
  have m := mul_nonneg (radius_nn u y.1.2) (dist_nonneg (x := x.2) (y := y.2))
  let L := dist x.1 y.1 + radius u y.1.2 * dist x.2 y.2
  have r : dist x.1 y.1 ≤ L := le_add_of_nonneg_right m
  have b : dist (radius u y.1.2 • P.vec x) (radius u y.1.2 • P.vec y) ≤ 2 * L := by
    rw [dist_smul₀,Real.norm_of_nonneg (radius_nn _ _)]
    apply (mul_le_mul_of_nonneg_left (P.vector_lip x y) (radius_nn _ _)).trans
    rw [mul_left_comm,Prod.dist_eq (x := x),mul_max_of_nonneg _ _ (radius_nn _ _)]
    exact mul_le_mul_of_nonneg_left
      (max_le ((mul_le_of_le_one_left dist_nonneg (radius_bd _ _)).trans r)
        (le_add_of_nonneg_left dist_nonneg)) zero_le_two
  rw [drift,drift,dist_smul₀,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100),← mul_assoc]
  have t := (dist_triangle _ _ _).trans (add_le_add (a.trans r) b)
  rw [← one_add_mul] at t
  exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 20 * (1/100))).trans
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left (dist_nonneg.trans r) (by norm_num))

end Patches
end
end Tame.Flow
end

/-! ## Tame.Continuation -/
section

/-!
# Continuation across compact families

The compactness and connectedness arguments of Sections 6 and 8 of
*Inscribed trefoils on tame knots*. Spaces of records may have infinitely
many components. No local connectedness or differentiability is assumed.
-/

namespace Tame.Continuation

open Set Function Topology

variable {X : Type*} [TopologicalSpace X] {L : Type*} {ι : Type*}

/-- A component inside an open set has a clopen neighborhood inside it. -/
theorem clopen_between [T2Space X] [CompactSpace X] (x : X) {U : Set X}
    (ho : IsOpen U) (hs : connectedComponent x ⊆ U) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  rw [connectedComponent_eq_iInter_isClopen] at hs
  let F := { s : Set X // IsClopen s ∧ x ∈ s }
  have e := disjoint_compl_left_iff_subset.mpr hs
  obtain ⟨s, h⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun p : F => p.val) (fun p => p.property.1.isClosed) e
  refine ⟨⋂ p ∈ s, p.val, isClopen_biInter_finset (fun p _ => p.property.1),
    mem_iInter₂.mpr (fun p _ => p.property.2), ?_⟩
  exact disjoint_compl_left_iff_subset.mp h

/-- A continuum meeting both a closed set and its complement has a
subcontinuum from the marked point to the boundary of the closed part.
The open set U only has to lie inside the closed part along S. -/
theorem component_leaves_open [T2Space X] {S C U : Set X}
    (cs : IsCompact S) (conn : IsConnected S) (hc : IsClosed C)
    (hu : IsOpen U) (inc : S ∩ U ⊆ C)
    {x z : X} (hx : x ∈ S) (xc : x ∈ C) (hz : z ∈ S) (out : z ∉ C) :
    ∃ A ⊆ S ∩ C, IsCompact A ∧ IsConnected A ∧ x ∈ A ∧ ∃ y ∈ A, y ∉ U := by
  let B := S ∩ C
  let p : B := ⟨x,hx,xc⟩
  let : CompactSpace B := isCompact_iff_compactSpace.mp (cs.inter_right hc)
  refine ⟨Subtype.val '' connectedComponent p,?_,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    mem_image_of_mem _ mem_connectedComponent,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    exact t.property
  by_contra! h
  obtain ⟨V,hv,vp,sub⟩ := clopen_between p (hu.preimage continuous_subtype_val)
    (fun y hy => h y.val (mem_image_of_mem _ hy))
  obtain ⟨W,hw,eq⟩ := isOpen_induced_iff.mp hv.isOpen
  have cw : IsClosed ((Subtype.val : B → X) '' V) :=
    (hv.isClosed.isCompact.image continuous_subtype_val).isClosed
  have inside : (Subtype.val : B → X) '' V ⊆ U ∩ W := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨sub ht,show t ∈ (Subtype.val : B → X) ⁻¹' W from eq.symm ▸ ht⟩
  have cover : S ⊆ U ∩ W ∪ ((Subtype.val : B → X) '' V)ᶜ :=
    fun _ _ => or_iff_not_imp_right.mpr fun e => inside (not_not.mp e)
  have ext : z ∉ (Subtype.val : B → X) '' V := by
    rintro ⟨y,_,rfl⟩
    exact out y.property.2
  obtain ⟨y,hy,⟨yu,yw⟩,avoid⟩ := conn.2 _ _ (hu.inter hw) cw.isOpen_compl cover
    ⟨x,hx,inside (mem_image_of_mem _ vp)⟩ ⟨z,hz,ext⟩
  exact avoid ⟨⟨y,hy,inc ⟨hy,yu⟩⟩,by rw [← eq]; exact yw,rfl⟩

/-- Sierpiński's partition theorem. While a continuum meets more than
one piece, discard the next piece by taking a component that reaches
outside the neighborhood of a different piece. -/
theorem one_closed_piece [T2Space X] [Countable ι] {S : Set X}
    (hcomp : IsCompact S) (hconn : IsConnected S)
    (F : ι → Set X) (closed : ∀ i, IsClosed (F i))
    (unique : ∀ x ∈ S, ∀ i j, x ∈ F i → x ∈ F j → i = j)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ F i) : ∃ i, S ⊆ F i := by
  classical
  by_contra fail
  have hv : ∀ i, ¬ S ⊆ F i := not_exists.mp fail
  let P := {T : Set X // T ⊆ S ∧ IsCompact T ∧ IsConnected T ∧ ∀ i, ¬ T ⊆ F i}
  have step (T : P) (i : ι) : ∃ R : P, R.val ⊆ T.val ∧ Disjoint R.val (F i) := by
    obtain ⟨sub,ct,conn,many⟩ := T.property
    by_cases d : Disjoint T.val (F i)
    · exact ⟨T,Subset.rfl,d⟩
    obtain ⟨x,hx,xi⟩ := not_disjoint_iff.mp d
    obtain ⟨y,hy,out⟩ := not_subset.mp (many i)
    obtain ⟨j,yj⟩ := hcover y (sub hy)
    have dis : Disjoint (T.val ∩ F j) (T.val ∩ F i) :=
      disjoint_left.mpr fun z a b => out ((unique z (sub a.1) j i a.2 b.2) ▸ yj)
    obtain ⟨U,V,op,ov,hu,hv,sep⟩ := SeparatedNhds.of_isCompact_isCompact
      (ct.inter_right (closed j)) (ct.inter_right (closed i)) dis
    have uc : U ⊆ Vᶜ := fun _ m => disjoint_left.mp sep m
    obtain ⟨R,inc,cr,con,yr,q,hq,nq⟩ := component_leaves_open ct conn ov.isClosed_compl op
      (inter_subset_right.trans uc) hy (uc (hu ⟨hy,yj⟩)) hx (fun h => h (hv ⟨hx,xi⟩))
    refine ⟨⟨R,(inc.trans inter_subset_left).trans sub,cr,con,?_⟩,inc.trans inter_subset_left,?_⟩
    · intro k all
      have e : j = k := unique y (sub hy) j k yj (all yr)
      subst k
      exact nq (hu ⟨(inc hq).1,all hq⟩)
    exact disjoint_left.mpr fun _ m h => (inc m).2 (hv ⟨(inc m).1,h⟩)
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨i, _⟩ := hcover x hx
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let C : ℕ → P := Nat.rec ⟨S, Subset.rfl, hcomp, hconn, hv⟩
    (fun n T => (step T (e n)).choose)
  have hC (n : ℕ) : (C (n+1)).val ⊆ (C n).val ∧ Disjoint (C (n+1)).val (F (e n)) :=
    (step (C n) (e n)).choose_spec
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (C n).val) (fun n => (hC n).1) (fun n => (C n).property.2.2.1.nonempty)
    hcomp (fun n => (C n).property.2.1.isClosed)
  obtain ⟨j, hj⟩ := hcover y ((C 0).property.1 (mem_iInter.mp hy 0))
  obtain ⟨n, rfl⟩ := he j
  exact disjoint_left.mp (hC n).2 (mem_iInter.mp hy (n+1)) hj

/-- Finite disjoint closed patches admit simultaneous disjoint open neighborhoods. -/
theorem separate_closed [NormalSpace X] [Finite ι] {A : ι → Set X}
    (c : ∀ i, IsClosed (A i)) (d : Pairwise (Disjoint on A)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ A i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  have nh : Pairwise (Disjoint on (fun i => 𝓝ˢ (A i))) :=
      fun i j h => disjoint_nhdsSet_nhdsSet (c i) (c j) (d h)
  exact nh.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (A i))

/-- Assign each point to the first clopen set that contains it. -/
theorem disjoint_refinement [Countable ι] (V : ι → Set X) (v : ∀ i, IsClopen (V i)) :
    ∃ W : ι → Set X, (∀ i, IsClopen (W i) ∧ W i ⊆ V i) ∧
      Pairwise (Disjoint on W) ∧ (⋃ i, V i) ⊆ ⋃ i, W i := by
  classical
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat ι
  let T (i : ι) := k ⁻¹' Iio (k i)
  let W (i : ι) := V i \ ⋃ j ∈ T i, V j
  have mem {i : ι} {x : X} (h : x ∈ W i) : ∀ j, x ∈ V j → k i ≤ k j :=
    fun j m => le_of_not_gt fun e => h.2 (mem_iUnion₂.mpr ⟨j,e,m⟩)
  refine ⟨W,?_,?_,?_⟩
  · intro i
    have fin : (T i).Finite := (finite_Iio (k i)).preimage hk.injOn
    exact ⟨(v i).diff (fin.isClopen_biUnion fun j _ => v j),sdiff_subset⟩
  · intro i j ne
    exact disjoint_left.mpr fun _ a b => ne (hk (le_antisymm (mem a _ b.1) (mem b _ a.1)))
  intro x hx
  obtain ⟨i,m⟩ := mem_iUnion.mp hx
  have exists' : ∃ n, ∃ j, x ∈ V j ∧ k j = n := ⟨_,i,m,rfl⟩
  obtain ⟨j,mj,e⟩ := Nat.find_spec exists'
  refine mem_iUnion.mpr ⟨j,mj,?_⟩
  intro a
  obtain ⟨l,lt,ml⟩ := mem_iUnion₂.mp a
  exact (show k l < k j from lt).not_ge (e.trans_le (Nat.find_min' exists' ⟨l,ml,rfl⟩))

theorem clopen_pieces {P : Set X} (hP : IsLindelof P)
    {V : ι → Set X} (cl : ∀ i, IsClopen (V i)) (cover : P ⊆ ⋃ i, V i) :
    ∃ S : Set ι, S.Countable ∧ ∃ W : S → Set X,
      (∀ i : S, IsClopen (W i) ∧ W i ⊆ V i.val) ∧
      Pairwise (Disjoint on W) ∧ P ⊆ ⋃ i, W i := by
  obtain ⟨S,ct,sub⟩ := hP.elim_countable_subcover V (fun i => (cl i).isOpen) cover
  let _ := ct.to_subtype
  obtain ⟨W,w,d,b⟩ := disjoint_refinement (fun i : S => V i.val) (fun _ => cl _)
  exact ⟨S,ct,W,w,d,sub.trans (by rwa [iUnion_subtype] at b)⟩

/-- Assign a locally constant label from a clopen neighborhood at each point.
This also applies to a subspace of the line which need not be compact. -/
theorem clopen_choice [LindelofSpace X] {U : ι → Set X}
    (h : ∀ x, ∃ i V, IsClopen V ∧ x ∈ V ∧ V ⊆ U i) :
    ∃ tag : X → ι, IsLocallyConstant tag ∧ ∀ x, x ∈ U (tag x) := by
  choose i V cv hit sub using h
  obtain ⟨S,_,W,w,d,b⟩ := clopen_pieces isLindelof_univ cv
    (fun x _ => mem_iUnion.mpr ⟨x,hit x⟩)
  choose j hj using fun x => mem_iUnion.mp (b (mem_univ x))
  refine ⟨fun x => i (j x).val,(IsLocallyConstant.iff_eventually_eq _).mpr ?_,
    fun x => sub _ ((w _).2 (hj x))⟩
  intro x
  filter_upwards [(w (j x)).1.isOpen.mem_nhds (hj x)] with y hy
  have z : j y = j x := by_contra fun n => disjoint_left.mp (d n) (hj y) hy
  rw [z]

def Unavoidable (T : ι → Set X) : Prop :=
  ∀ tag : X → ι, IsLocallyConstant tag → ∃ x, x ∈ T (tag x)

/-- If no component meets all closed targets, one can locally choose
a missed target. -/
theorem Unavoidable.component [T2Space X] [CompactSpace X]
    {T : ι → Set X} (h : Unavoidable T) (hc : ∀ i, IsClosed (T i)) :
    ∃ x, ∀ i, ∃ y ∈ connectedComponent x, y ∈ T i := by
  by_contra! hn
  obtain ⟨tag,lc,miss⟩ := clopen_choice (U := fun i => (T i)ᶜ) (by
    intro x
    obtain ⟨i,hi⟩ := hn x
    exact ⟨i,clopen_between x (hc i).isOpen_compl (fun y hy => hi y hy)⟩)
  obtain ⟨x,hx⟩ := h tag lc
  exact miss x hx

end Tame.Continuation
end

/-! ## Intrexagon.ComponentGroups -/
section

/-!
# Assigning one label on each clopen part

On a compact metrizable space, if each component meeting a specified
subset is contained in a suitable open set, we can select disjoint
clopen parts covering that subset. Parts can meet its complement.
-/
namespace Tame.Clear
open Set Topology Function
noncomputable section

variable {X : Type} [MetricSpace X]

structure PiecesOn {ι : Type} (B C : Set X) (W : ι → Set X) : Prop where
  comp : ∀ i, IsCompact (W i)
  comp' : ∀ i, IsCompact (C \ W i)
  sub : ∀ i, W i ⊆ C
  dis : Pairwise fun i j => Disjoint (W i) (W j)
  cover : B ⊆ ⋃ i, W i

theorem groups {Y : Type} {B C : Set X} (c : IsCompact C) (m : B ⊆ C)
    (U : Y → Set X) (op : ∀ y, IsOpen (U y))
    (h : ∀ x : C, x.val ∈ B → ∃ y, connectedComponent x ⊆ Subtype.val ⁻¹' U y) :
    ∃ ι : Type, Countable ι ∧ ∃ (W : ι → Set X) (n : ι → Y),
      PiecesOn B C W ∧ ∀ i, W i ⊆ U (n i) := by
  let _ := isCompact_iff_compactSpace.mp c
  let P : Set C := Subtype.val ⁻¹' B
  choose n good using fun x : P => h x x.property
  choose V cv hit sub using fun x : P =>
    Continuation.clopen_between x.val ((op _).preimage continuous_subtype_val) (good x)
  obtain ⟨S,ct,W,w,d,b⟩ := Continuation.clopen_pieces (HereditarilyLindelofSpace.isLindelof P)
    cv (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hit _⟩)
  refine ⟨S,ct.to_subtype,fun i => Subtype.val '' W i,fun i => n i.val,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun i => (w i).1.isClosed.isCompact.image continuous_subtype_val
  · intro i
    simpa only [image_compl_eq_range_sdiff_image Subtype.val_injective,Subtype.range_coe] using
      (w i).1.compl.isClosed.isCompact.image continuous_subtype_val
  · exact fun _ => image_subset_iff.mpr fun x _ => x.property
  · exact fun _ _ ne => disjoint_image_of_injective Subtype.val_injective (d ne)
  · intro x hx
    obtain ⟨i,a⟩ := mem_iUnion.mp (b (show (⟨x,m hx⟩ : C) ∈ P from hx))
    exact mem_iUnion.mpr ⟨i,_,a,rfl⟩
  exact fun i => image_subset_iff.mpr ((w i).2.trans (sub _))

end
end Tame.Clear
end

/-! ## Intrexagon.RealComponents -/
section

/-!
# Clopen neighborhoods in an arbitrary subspace of the line

No compactness is needed. Cut between the point and the last obstacle
on either side, allowing the cut itself to be an omitted endpoint.
-/
namespace Tame.Flow
open Set Filter Topology Function
noncomputable section

private theorem left_of_open {α : Type} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {S U : Set α} (x : S)
    (o : IsOpen U) (safe : ∀ y, Icc y x.val ⊆ S → y ≤ x.val → y ∈ U) :
    ∃ V : Set S, IsClopen V ∧ x ∈ V ∧ ∀ y ∈ V, y.val ≤ x.val → y.val ∈ U := by
  let T := (S ∩ Iic x.val) \ U
  rcases T.eq_empty_or_nonempty with t|n
  · refine ⟨univ,isClopen_univ,mem_univ _,fun y _ l => by_contra fun m => ?_⟩
    exact notMem_empty y.val (t ▸ (show y.val ∈ T from ⟨⟨y.property,l⟩,m⟩))
  have b : BddAbove T := ⟨x.val,fun _ m => m.1.2⟩
  have e := csSup_le n (show ∀ y ∈ T, y ≤ x.val from fun _ m => m.1.2)
  have z : sSup T ∉ U := closure_minimal (show T ⊆ Uᶜ from fun _ m => m.2)
    o.isClosed_compl (csSup_mem_closure n b)
  obtain ⟨a,⟨l,r⟩,miss⟩ := not_subset.mp (fun h => z (safe _ h e))
  have ax := r.lt_of_ne (fun h => miss (h.symm ▸ x.property))
  let V := (Subtype.val : S → α) ⁻¹' Ioi a
  have c : IsClosed V := by
    have eq : V = (Subtype.val : S → α) ⁻¹' Ici a := by
      ext y
      exact (lt_iff_le_and_ne.trans (and_iff_left (show a ≠ y.val from
        fun e => miss (e.symm ▸ y.property))))
    rw [eq]
    exact isClosed_Ici.preimage continuous_subtype_val
  refine ⟨V,⟨c,isOpen_Ioi.preimage continuous_subtype_val⟩,ax,fun y m yx => by_contra fun no => ?_⟩
  exact (show a < y.val from m).not_ge ((le_csSup b (show y.val ∈ T from
    ⟨⟨y.property,yx⟩,no⟩)).trans l)

theorem clopen_line {S U : Set ℝ} (x : S) (o : IsOpen U)
    (inc : connectedComponentIn S x.val ⊆ U) :
    ∃ V : Set S, IsClopen V ∧ x ∈ V ∧ V ⊆ Subtype.val ⁻¹' U := by
  obtain ⟨A,c,a,h⟩ := left_of_open x o (fun y s l =>
    inc (isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr l) s
      (left_mem_Icc.mpr l)))
  obtain ⟨B,d,b,k⟩ := left_of_open (α := ℝᵒᵈ) (S := S) (U := U) x o
    (fun y s l => inc (isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr
      (show x.val ≤ y from l)) (show Icc x.val y ⊆ S from fun _ m => s ⟨m.2,m.1⟩)
      (right_mem_Icc.mpr l)))
  exact ⟨A ∩ B,c.inter d,⟨a,b⟩,fun y m => (le_total y.val x.val).elim (h y m.1) (k y m.2)⟩

theorem choose_on_components {ι : Type} {S : Set ℝ} (U : ι → Set ℝ) (o : ∀ i, IsOpen (U i))
    (has : ∀ x ∈ S, ∃ i, connectedComponentIn S x ⊆ U i) :
    ∃ f : S → ι, IsLocallyConstant f ∧ ∀ x, x.val ∈ U (f x) := by
  apply Continuation.clopen_choice (U := fun i => (Subtype.val : S → ℝ) ⁻¹' U i)
  intro x
  obtain ⟨v,ok⟩ := has x x.property
  exact ⟨v,clopen_line x (o _) ok⟩

theorem two_groups {S U V : Set ℝ} (u : IsOpen U) (v : IsOpen V)
    (ok : ∀ x ∈ S, connectedComponentIn S x ⊆ U ∨ connectedComponentIn S x ⊆ V) :
    ∃ W : Set S, IsClopen W ∧ W ⊆ Subtype.val ⁻¹' U ∧ Wᶜ ⊆ Subtype.val ⁻¹' V := by
  let A (i : Bool) := if i then U else V
  have o (i) : IsOpen (A i) := by cases i <;> simp [A,u,v]
  have c (x) (m : x ∈ S) : ∃ i, connectedComponentIn S x ⊆ A i :=
    (ok x m).elim (fun k => ⟨true,k⟩) (fun k => ⟨false,k⟩)
  obtain ⟨f,l,h⟩ := choose_on_components A o c
  refine ⟨f ⁻¹' {true},⟨isOpen_compl_iff.mp (l {true}ᶜ),l _⟩,?_,?_⟩
  · intro x m
    have q : f x = true := m
    simpa only [q,A,↓reduceIte,mem_preimage] using h x
  intro x m
  have q : f x = false := Bool.eq_false_iff.mpr m
  simpa [q,A] using h x

end
end Tame.Flow
end

/-! ## Intrexagon.Collision -/
section

/-!
# Collision events and their original pairs

The original pair is recovered continuously from a collision and
its time by undoing the vertical displacement. The same formula
works at every event, with no division by the displacement.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

abbrev Pair := Strip × Strip
abbrev Dir := {n : Z // ‖n‖ = 1}

def bad (A B : Set Strip) : Set Pair :=
  {x | x ∈ A ×ˢ B ∧ x.1.2 = x.2.2 ∧ x.2.1 < x.1.1}

def along (A B : Set Strip) (n : Z) : Set Pair :=
  {x | x ∈ A ×ˢ B ∧ ∃ a : ℝ, 0 < a ∧ x.2.2 = x.1.2 + a • n}

def NoRay (A B : Set Strip) :=
  ∀ x ∈ bad A B, ∃ n : Dir,
    connectedComponentIn (closure (bad A B)) x ⊆ (closure (along A B n.val))ᶜ

def MeetAt (A B : Set Strip) (u : Z) := ∀ x ∈ A, x ∈ B → x.2 = u

variable {A B : Set Strip} {u : Z}

theorem bad_compact (ca : IsCompact A) (cb : IsCompact B) :
    IsCompact (closure (bad A B)) :=
  (ca.prod cb).of_isClosed_subset isClosed_closure (closure_minimal
    (fun _ h => h.1) (ca.prod cb).isClosed)

theorem NoRay.parts (h : NoRay A B) (ca : IsCompact A) (cb : IsCompact B) :
    ∃ (ι : Type) (D : ι → Set Pair) (n : ι → Dir),
      (∀ i, IsClosed (D i) ∧ IsClosed (closure (bad A B) \ D i) ∧
        D i ⊆ (closure (along A B (n i).val))ᶜ) ∧ Pairwise (Disjoint on D) ∧
      bad A B ⊆ ⋃ i, D i := by
  obtain ⟨ι,_,W,n,w,g⟩ := Clear.groups (bad_compact ca cb) (B := bad A B) subset_closure
    (fun n : Dir => (closure (along A B n.val))ᶜ) (fun _ => isClosed_closure.isOpen_compl)
    (fun x hx => by
      obtain ⟨n,e⟩ := h _ hx
      rw [connectedComponentIn_eq_image x.property] at e
      exact ⟨n,image_subset_iff.mp e⟩)
  exact ⟨ι,W,n,fun i => ⟨(w.comp i).isClosed,(w.comp' i).isClosed,g i⟩,w.dis,w.cover⟩

namespace Speed
variable (d : Speed A B u)

def liftAt (e : Event) : Strip := (e.1.1+e.2*d.v e.1.2,e.1.2)
def recover (e : Event) : Pair := (d.liftAt e,e.1)

theorem lift_cont : Continuous d.liftAt :=
  (continuous_fst.fst.add (continuous_snd.mul (d.cont.comp continuous_fst.snd))).prodMk
    continuous_fst.snd

theorem recover_cont : Continuous d.recover := d.lift_cont.prodMk continuous_fst

theorem lift_fall (a : Strip) (s : ℝ) : d.liftAt (d.fall a s,s) = a := by
  simp [liftAt,fall]

def crashes : Set Event :=
  {e | e.2 ∈ Icc (0:ℝ) 1 ∧ e.1.2 ≠ u ∧ d.recover e ∈ A ×ˢ B}

theorem crashes_bad (meet : MeetAt A B u) {e : Event} (m : e ∈ d.crashes) :
    e.2 ∈ Ioo (0:ℝ) 1 ∧ d.recover e ∈ bad A B := by
  obtain ⟨⟨lo,hi⟩,ne,a,b⟩ := m
  have lt : e.1.1 < (d.liftAt e).1 := by
    have le : e.1.1 ≤ (d.liftAt e).1 := le_add_of_nonneg_right (mul_nonneg lo (d.nn _))
    exact le.lt_of_ne (fun eq => ne (meet _ (show e.1 ∈ A from
      (show d.liftAt e = e.1 from Prod.ext eq.symm rfl) ▸ a) b))
  have good := d.good (d.liftAt e) a e.1 b rfl ne
  change e.1.1 < e.1.1+e.2*d.v e.1.2 at lt
  change e.1.1+e.2*d.v e.1.2 - e.1.1 < d.v e.1.2 at good
  exact ⟨⟨lo.lt_of_ne (by intro h; rw [← h] at lt; linarith),
    hi.lt_of_ne (by intro h; rw [h] at good; linarith)⟩,⟨a,b⟩,rfl,lt⟩

end Speed
end
end Tame.Flow
end

/-! ## Intrexagon.Forbidden -/
section

/-!
# Forbidden horizontal steps

At an event x the original moving point is given by liftAt. A
proposed positive step is forbidden if its endpoint is on the fixed
set while the original point is on the moving set. End times are
forbidden without any further conditions.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

variable {A B : Set Strip} {u : Z}

namespace Speed
variable (d : Speed A B u)

def propose (n : Z) (x : Event × ℝ) : Pair :=
  (d.liftAt x.1,x.1.1.1,x.1.1.2+x.2 • n)

theorem propose_cont (n : Z) : Continuous (d.propose n) :=
  (d.lift_cont.comp continuous_fst).prodMk (continuous_fst.fst.fst.prodMk
    (continuous_fst.fst.snd.add (continuous_snd.smul continuous_const)))

def forbidden (n : Z) : Set (Event × ℝ) :=
  {x | x.1.2 ∈ Ioo (0:ℝ) 1}ᶜ ∪ d.propose n ⁻¹' along A B n

theorem safe (n : Z) {e : Event} (t : e.2 ∈ Ioo (0:ℝ) 1)
    (a : d.recover e ∉ closure (along A B n)) :
    (e,0) ∉ closure (d.forbidden n) := by
  have op : IsOpen {x : Event × ℝ | x.1.2 ∈ Ioo (0:ℝ) 1} :=
    isOpen_Ioo.preimage continuous_fst.snd
  rw [forbidden,closure_union,op.isClosed_compl.closure_eq]
  rintro (h|h)
  · exact h t
  have v := (d.propose_cont n).closure_preimage_subset (along A B n) h
  apply a
  change d.propose n (e,0) ∈ closure (along A B n) at v
  simpa only [propose,recover,zero_smul,add_zero,Prod.mk.eta] using v

theorem patches (ca : IsCompact A) (cb : IsCompact B) (meet : MeetAt A B u)
    (h : NoRay A B) :
    ∃ (ι : Type) (P : Patches Event ι), d.crashes ⊆ ⋃ i, P.D i ∧
      ∀ i, P.F i = d.forbidden (P.n i) := by
  obtain ⟨ι,E,n,g,di,sub⟩ := h.parts ca cb
  let D (i : ι) := d.crashes ∩ d.recover ⁻¹' E i
  have apart : Pairwise (Disjoint on D) :=
    fun _ _ ne => disjoint_left.mpr fun _ a b => disjoint_left.mp (di ne) a.2 b.2
  have sep (i : ι) (e : Event) (a : e ∈ D i) : e ∉ closure ((⋃ j, D j) \ D i) := by
    let C := d.recover ⁻¹' (closure (bad A B) \ E i)
    have c : IsClosed C := (g i).2.1.preimage d.recover_cont
    have inc : (⋃ j, D j) \ D i ⊆ C := by
      rintro x ⟨b,nx⟩
      obtain ⟨j,q,_⟩ := mem_iUnion.mp b
      exact ⟨subset_closure (d.crashes_bad meet q).2,fun v => nx ⟨q,v⟩⟩
    exact fun m => (closure_minimal inc c m).2 a.2
  have good (i : ι) (x : Event) (a : x ∈ D i) :
      (x,0) ∉ closure (d.forbidden (n i).val) :=
    d.safe _ (d.crashes_bad meet a.1).1 ((g i).2.2 a.2)
  let P : Patches Event ι :=
    ⟨D,fun i => (n i).val,fun i => d.forbidden (n i).val,fun i => (n i).property,apart,sep,good⟩
  refine ⟨ι,P,?_,fun _ => rfl⟩
  intro x hx
  obtain ⟨i,a⟩ := mem_iUnion.mp (sub (d.crashes_bad meet hx).2)
  exact mem_iUnion.mpr ⟨i,hx,a⟩

end Speed

namespace Patches
variable {ι : Type} (P : Patches Event ι)

theorem drift_active {x : Event} (h : P.drift u x ≠ 0) :
    ∃ i k, 0 < k ∧ P.drift u x = k • P.n i ∧ (x,k) ∉ P.F i := by
  rcases P.cases_vec x with z|⟨i,_,e⟩
  · exact (h (by simp [drift,z])).elim
  let k := (1/100:ℝ) * (radius u x.1.2 * P.amp i x)
  have form : P.drift u x = k • P.n i := by rw [drift,e,smul_smul,smul_smul,mul_assoc]
  have nn : 0 ≤ k := mul_nonneg (by norm_num) (mul_nonneg (radius_nn _ _) (P.nn _ _))
  have pos := nn.lt_of_ne (by rintro n; exact h (by rw [form,← n,zero_smul]))
  have lt : k < P.amp i x := by
    have t : 0 < radius u x.1.2 * P.amp i x := pos_of_mul_pos_right pos (by norm_num : (0:ℝ) ≤ 1/100)
    exact (mul_lt_of_lt_one_left t (by norm_num : (1/100:ℝ) < 1)).trans_le
      (mul_le_of_le_one_left (P.nn i x) (radius_bd u x.1.2))
  exact ⟨i,k,pos,form,P.avoids _ _ nn lt⟩

end Patches

end
end Tame.Flow
end

/-! ## Intrexagon.Detour -/
section

/-!
# A collision-free path with the prescribed endpoints

We give one Lipschitz field in space-time. It vanishes at both
end times and on the central line. At each genuine collision it
is nonzero, while a nonzero step always stays strictly below
the first forbidden length.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

variable {A B : Set Strip} {u : Z}

structure Detour (d : Speed A B u) where
  w : Event → Z
  cont : Continuous w
  bd : ∀ e, ‖w e‖ ≤ 1
  lip : ∀ x y : Event, 20 * dist (w x) (w y) ≤ dist x.1 y.1 + radius u y.1.2 * dist x.2 y.2
  ends : ∀ e : Event, e.2 ∉ Ioo (0:ℝ) 1 → w e = 0
  axis : ∀ e : Event, e.1.2 = u → w e = 0
  miss : ∀ e : Event, e.2 ∈ Icc (0:ℝ) 1 → e.1.2 ≠ u → d.liftAt e ∈ A →
    (e.1.1,e.1.2+w e) ∉ B

theorem Speed.detour (d : Speed A B u) (ca : IsCompact A) (cb : IsCompact B)
    (meet : MeetAt A B u) (h : NoRay A B) : Nonempty (Detour d) := by
  obtain ⟨ι,P,cover,f⟩ := d.patches ca cb meet h
  refine ⟨P.drift u,P.drift_cont u,P.drift_small u,P.drift_lip u,?_,?_,?_⟩
  · intro x e
    by_contra ne
    obtain ⟨i,k,_,_,safe⟩ := P.drift_active ne
    rw [f] at safe
    exact safe (Or.inl e)
  · intro x eq
    simp [Patches.drift,eq,radius_zero]
  intro x t n a b
  by_cases eq : P.drift u x = 0
  · rw [eq,add_zero,Prod.mk.eta] at b
    have m : x ∈ d.crashes := ⟨t,n,a,b⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover m)
    exact (smul_ne_zero (by norm_num : (1/100:ℝ) ≠ 0)
      (smul_ne_zero (radius_pos n).ne' (P.nonzero hi))) eq
  obtain ⟨i,k,pos,form,safe⟩ := P.drift_active eq
  rw [f] at safe
  rw [form] at b
  exact safe (Or.inr ⟨⟨a,b⟩,k,pos,rfl⟩)

namespace Detour
variable {d : Speed A B u} (h : Detour d)

def push (e : Event) : Strip := (e.1.1,e.1.2+h.w e)
def travel (a : Strip) (s : ℝ) := h.push (d.fall a s,s)

theorem push_cont : Continuous h.push :=
  continuous_fst.fst.prodMk (continuous_fst.snd.add h.cont)

theorem clears (a : Strip) (s : ℝ) (ha : a ∈ A) (ne : a.2 ≠ u) (s0 : s ∈ Icc (0:ℝ) 1) :
    h.travel a s ∉ B := h.miss (d.fall a s,s) s0 ne (by rwa [d.lift_fall])

theorem fixed_time (a : Strip) (s : ℝ) (e : s ∉ Ioo (0:ℝ) 1) :
    h.travel a s = d.fall a s := by
  rw [travel,push,h.ends (d.fall a s,s) e,add_zero]
theorem fixed_axis (a : Strip) (s : ℝ) (p : a.2 = u) : h.travel a s = a := by
  rw [travel,push,h.axis (d.fall a s,s) p,add_zero,Prod.mk.eta]
  simp [Speed.fall,show d.v a.2 = 0 by rw [p,d.zero]]

end Detour
end
end Tame.Flow
end

/-! ## Intrexagon.Timing -/
section

/-!
# Changing the clock along a collision-free path

The clock is evaluated in the intermediate coordinates after vertical
descent and before the horizontal detour. This convention makes the
inverse vertical step explicit even for a clock depending on height.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Function PL
noncomputable section
variable {A B : Set Strip} {u : Z} {d : Speed A B u}

structure Timing (d : Speed A B u) (s : Strip → ℝ) : Prop where
  cont : Continuous s
  unit : ∀ q, s q ∈ Icc (0:ℝ) 1
  vert : ∀ x y : Strip, x.2 = y.2 → d.M * dist (s x) (s y) ≤ dist x.1 y.1 / 2
  hor : ∀ x y : Strip, x.1 = y.1 → radius u y.2 * dist (s x) (s y) ≤ 8 * dist x.2 y.2

structure Realizes (h : Detour d) (s : Strip → ℝ) (F : Strip ≃ₜ Strip) : Prop where
  appr : Made F
  form : ∀ q, F (d.liftAt (q,s q)) = h.push (q,s q)
  onto : ∀ x, ∃ q, x = d.liftAt (q,s q)

variable {s : Strip → ℝ}

theorem Timing.vertical (a : Timing d s) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ q, F q = d.liftAt (q,s q) := by
  let b (q : Strip) := s q * d.v q.2
  have c : Continuous b := a.cont.mul (d.cont.comp continuous_snd)
  have bd (q) : |b q| ≤ d.M := by
    rw [abs_of_nonneg (show 0 ≤ b q from mul_nonneg (a.unit q).1 (d.nn q.2))]
    exact (mul_le_of_le_one_left (d.nn _) (a.unit q).2).trans (d.bd _)
  apply rising_map c bd
  intro x y e lt
  apply drift_lt lt
  have l := a.vert x y e
  unfold b
  rw [e,Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg (d.nn _),← Real.dist_eq]
  rw [mul_comm (dist _ _),mul_comm,← le_div_iff₀ zero_lt_two]
  exact (mul_le_mul_of_nonneg_right (d.bd y.2) dist_nonneg).trans l

theorem Timing.horizontal (a : Timing d s) (h : Detour d) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ q, F q = h.push (q,s q) := by
  have c : Continuous (fun q => h.w (q,s q)) := h.cont.comp (continuous_id.prodMk a.cont)
  apply horizontal_map c (fun q => h.bd (q,s q))
  intro x y e
  have l : 20 * dist (h.w (x,s x)) (h.w (y,s y)) ≤
      dist x y + radius u y.2 * dist (s x) (s y) := h.lip _ _
  rw [Prod.dist_eq (x := x),e,dist_self,max_eq_right dist_nonneg] at l
  replace l := l.trans (add_le_add le_rfl (a.hor x y e))
  rw [← one_add_mul] at l
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+8 by norm_num)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (1+8:ℝ)*2 ≤ 20) dist_nonneg).trans l

theorem Timing.realize (a : Timing d s) (h : Detour d) : ∃ F, Realizes h s F := by
  obtain ⟨G,g,k⟩ := a.vertical
  obtain ⟨H,b,m⟩ := a.horizontal h
  refine ⟨G.symm.trans H,g.symm.trans b,?_,?_⟩
  · intro q
    rw [← k,Homeomorph.trans_apply,G.symm_apply_apply,m]
  intro x
  exact ⟨G.symm x,by rw [← k,G.apply_symm_apply]⟩

theorem Realizes.travel {h : Detour d} {F : Strip ≃ₜ Strip} (f : Realizes h s F)
    {a : Strip} {r : ℝ} (e : s (d.fall a r) = r) : F a = h.travel a r := by
  have x := f.form (d.fall a r)
  rwa [e,d.lift_fall] at x

theorem push_fixed (h : Detour d) (q : Strip) {e : ℝ} (endpt : e ∉ Ioo (0:ℝ) 1) :
    h.push (q,e) = q := by
  rw [Detour.push,h.ends (q,e) endpt,add_zero]

end
end Tame.Flow
end

/-! ## Intrexagon.Phase -/
section

/-!
# A local interpolation between two stages of a radial pass

An endpoint is either zero or one. The profile b gives the desired
time on each vertical line. A cutoff in the intermediate coordinates
allows us to change stages on one set while leaving a second fixed.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn PL
noncomputable section
variable {A B : Set Strip} {u : Z} {d : Speed A B u} {e : ℝ} {b : Z → ℝ}

def Edge (e : ℝ) := e = 0 ∨ e = 1

theorem Edge.unit (h : Edge e) : e ∈ Icc (0:ℝ) 1 := by rcases h with rfl|rfl <;> simp
theorem Edge.out (h : Edge e) : e ∉ Ioo (0:ℝ) 1 := by rcases h with rfl|rfl <;> simp

structure Profile (u : Z) (e : ℝ) (b : Z → ℝ) : Prop where
  edge : Edge e
  cont : Continuous b
  unit : ∀ p, b p ∈ Icc (0:ℝ) 1
  lip : ∀ p q, radius u q * dist (b p) (b q) ≤ 6 * dist p q
  near : ∃ a > 0, ∀ p, b p ≠ e → a ≤ dist p u

def mix (e r t : ℝ) := e + r * (t-e)
def stage (e : ℝ) (b : Z → ℝ) (r : ℝ) (p : Z) := mix e r (b p)
def clock (e : ℝ) (b : Z → ℝ) (r : ℝ) (x : Strip) := stage e b r x.2

theorem mix_unit {x y r : ℝ} (a : x ∈ Icc (0:ℝ) 1) (c : y ∈ Icc (0:ℝ) 1)
    (m : r ∈ Icc (0:ℝ) 1) : mix x r y ∈ Icc (0:ℝ) 1 := by
  simpa [AffineMap.lineMap_apply,mix,add_comm] using (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).lineMap_mem a c m

theorem mix_gap {x y : ℝ} (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1)
    (r s : ℝ) : dist (mix x r y) (mix x s y) ≤ dist r s := by
  rw [mix,mix,dist_add_left,Real.dist_eq,← sub_mul,abs_mul,Real.dist_eq]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ a.1).trans b.2,(sub_le_self _ b.1).trans a.2⟩

theorem mix_change (x y z : ℝ) {r : ℝ} (m : r ∈ Icc (0:ℝ) 1) :
    dist (mix x r y) (mix x r z) ≤ dist y z := by
  rw [mix,mix,dist_add_left,Real.dist_eq,← mul_sub,abs_mul,sub_sub_sub_cancel_right,
    Real.dist_eq,abs_of_nonneg m.1]
  exact mul_le_of_le_one_left (abs_nonneg _) m.2

theorem mix_small (r s : ℝ) {a : ℝ} (m : a ∈ Icc (0:ℝ) 1) :
    dist r (mix r a s) ≤ dist r s := by
  simpa only [mix,sub_self,mul_zero,add_zero] using mix_change r r s m

variable (d) in
theorem Profile.timing (h : Profile u e b) {c : Strip → ℝ} (cc : Continuous c)
    (m : ∀ q, c q ∈ Icc (0:ℝ) 1)
    (lip : ∀ x y, (2*d.M+1) * dist (c x) (c y) ≤ dist x y) :
    Timing d (fun q => stage e b (c q) q.2) := by
  have k (x y) : dist (c x) (c y) ≤ dist x y :=
    (le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_left (mul_nonneg zero_le_two d.pos.le))).trans (lip x y)
  refine ⟨continuous_const.add (cc.mul ((h.cont.comp continuous_snd).sub continuous_const)),
    fun q => mix_unit h.edge.unit (h.unit _) (m q),?_,?_⟩
  · intro x y a
    rw [stage,stage,a]
    have le := lip x y
    rw [Prod.dist_eq (x := x),a,dist_self,max_eq_left dist_nonneg] at le
    apply (mul_le_mul_of_nonneg_left (mix_gap h.edge.unit (h.unit y.2) (c x) (c y)) d.pos.le).trans
    rw [le_div_iff₀ zero_lt_two,mul_comm,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans le
  intro x y a
  have w := k x y
  rw [Prod.dist_eq (x := x),a,dist_self,max_eq_right dist_nonneg] at w
  have l : dist (stage e b (c x) x.2) (stage e b (c y) y.2) ≤
      dist x.2 y.2 + dist (b x.2) (b y.2) :=
    (dist_triangle _ (stage e b (c y) x.2) _).trans
      (add_le_add ((mix_gap h.edge.unit (h.unit x.2) _ _).trans w)
        (mix_change _ _ _ (m y)))
  apply (mul_le_mul_of_nonneg_left l (radius_nn u y.2)).trans
  have r := mul_le_of_le_one_left (dist_nonneg (x := x.2) (y := y.2)) (radius_bd u y.2)
  rw [mul_add]
  exact (add_le_add r (h.lip x.2 y.2)).trans
    (by rw [← one_add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)

theorem Profile.clock (h : Profile u e b) (d : Speed A B u) {r : ℝ}
    (m : r ∈ Icc (0:ℝ) 1) : Timing d (clock e b r) :=
  h.timing d continuous_const (fun _ => m) (by intro x y; simp)

def switch (e : ℝ) (b : Z → ℝ) (r s : ℝ) (τ : Strip → ℝ) (x : Strip) :=
  stage e b (mix r (τ x) s) x.2

structure Gate (τ : Strip → ℝ) (k : ℝ) : Prop where
  pos : 0 < k
  cont : Continuous τ
  unit : ∀ x, τ x ∈ Icc (0:ℝ) 1
  lip : ∀ x y, k * dist (τ x) (τ y) ≤ dist x y

theorem Profile.switch (h : Profile u e b) {τ : Strip → ℝ} {k r s : ℝ}
    (g : Gate τ k) (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (close : (2*d.M+1) * dist r s ≤ k) : Timing d (switch e b r s τ) := by
  apply h.timing d (c := fun x => mix r (τ x) s)
    (continuous_const.add (g.cont.mul continuous_const))
    (fun x => mix_unit hr hs (g.unit x))
  intro x y
  rw [mix,mix,dist_add_left,Real.dist_eq,← sub_mul,abs_mul,← Real.dist_eq,← Real.dist_eq,
    dist_comm s r,mul_comm (dist (τ x) _),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right close dist_nonneg).trans (g.lip x y)

theorem Profile.stage_cont (h : Profile u e b) :
    Continuous (fun x : ℝ × Z => stage e b x.1 x.2) :=
  continuous_const.add (continuous_fst.mul ((h.cont.comp continuous_snd).sub continuous_const))

end
end Tame.Flow
end

/-! ## Intrexagon.TransportGate -/
section

/-!
# One cutoff scale works along a whole pass away from the axis

The cutoff equals one on the new intermediate positions of the
moving set. It is zero at all intermediate positions mapping onto
the fixed set at the old stage.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn PL
noncomputable section

theorem margin {X : Type*} [MetricSpace X] {S T : Set X}
    (cl : IsClosed S) (cp : IsCompact T) (d : Disjoint S T) :
    ∃ k > 0, ∀ x ∈ T, 2*k ≤ buffer S x := by
  by_cases h : T.Nonempty
  · obtain ⟨x,hx,f⟩ := cp.exists_isMinOn h (buffer_cont S).continuousOn
    have p := buffer_pos (S := S) (x := x) (by
      rw [cl.closure_eq]
      exact fun m => disjoint_left.mp d m hx)
    exact ⟨buffer S x / 2,half_pos p,fun y hy => (le_of_eq (mul_div_cancel₀ _
      (by norm_num : (2:ℝ) ≠ 0))).trans (f hy)⟩
  exact ⟨1,zero_lt_one,fun x hx => (h ⟨x,hx⟩).elim⟩

def gate (S : Set (ℝ × Strip)) (k r : ℝ) (q : Strip) := min 1 (buffer S (r,q) / k)

theorem gate_good (S : Set (ℝ × Strip)) {k : ℝ} (kp : 0 < k) (r : ℝ) :
    Gate (gate S k r) k := by
  refine ⟨kp,continuous_const.min
    (((buffer_cont S).comp (continuous_const.prodMk continuous_id)).div_const _),
    fun q => ⟨le_min zero_le_one (div_nonneg (buffer_nn _ _) kp.le),min_le_left _ _⟩,?_⟩
  intro x y
  rw [Real.dist_eq,gate,gate]
  apply (mul_le_mul_of_nonneg_left (abs_min_sub_min_le_max _ _ _ _) kp.le).trans
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),← sub_div,abs_div,abs_of_pos kp,
    mul_div_cancel₀ _ kp.ne']
  simpa only [dist_prod_same_left] using buffer_lip S (r,x) (r,y)

variable {A B : Set Strip} {u : Z} {d : Speed A B u} {e : ℝ} {b : Z → ℝ}

structure Switchable (h : Detour d) (e : ℝ) (b : Z → ℝ) (r s k : ℝ) (τ : Strip → ℝ) : Prop
    extends Gate τ k where
  onA : ∀ a ∈ A, b a.2 ≠ e → τ (d.fall a (stage e b s a.2)) = 1
  onB : ∀ q, h.push (q,clock e b r q) ∈ B → τ q = 0

theorem Profile.gates (f : Profile u e b) (h : Detour d) (ca : IsCompact A) (cb : IsCompact B) :
    ∃ k > 0, ∀ r s, s ∈ Icc (0:ℝ) 1 → dist r s ≤ k → ∃ τ, Switchable h e b r s k τ := by
  obtain ⟨l,pos,away⟩ := f.near
  let t (x : ℝ × Strip) := stage e b x.1 x.2.2
  have ct : Continuous t := f.stage_cont.comp (continuous_fst.prodMk continuous_snd.snd)
  let S := {x : ℝ × Strip | h.push (x.2,t x) ∈ B}
  let E := Icc (0:ℝ) 1 ×ˢ (A ∩ {a : Strip | l ≤ dist a.2 u})
  let g (x : ℝ × Strip) := (x.1,d.fall x.2 (t x))
  have cl : IsClosed S := cb.isClosed.preimage (h.push_cont.comp (continuous_snd.prodMk ct))
  have cp : IsCompact E := isCompact_Icc.prod (ca.inter_right
    (isClosed_le continuous_const (continuous_snd.dist continuous_const)))
  have cg : Continuous g := continuous_fst.prodMk (d.fall_cont.comp (continuous_snd.prodMk ct))
  have dis : Disjoint S (g '' E) := by
    apply disjoint_left.mpr
    rintro _ m ⟨⟨s,a⟩,⟨hs,ha,la⟩,rfl⟩
    have ne : a.2 ≠ u := dist_pos.mp (pos.trans_le la)
    exact h.clears a _ ha ne (mix_unit f.edge.unit (f.unit a.2) hs) m
  obtain ⟨k,kp,M⟩ := margin cl (cp.image cg) dis
  refine ⟨k,kp,?_⟩
  intro r s hs rs
  refine ⟨gate S k r,gate_good S kp r,?_,?_⟩
  · intro a ha ne
    let q := d.fall a (stage e b s a.2)
    have w : 2*k ≤ buffer S (s,q) := M (g (s,a)) ⟨_,⟨hs,ha,away _ ne⟩,rfl⟩
    have l := (abs_le.mp (buffer_lip S (r,q) (s,q))).1
    rw [dist_prod_same_right] at l
    exact min_eq_left ((one_le_div kp).mpr (show k ≤ buffer S (r,q) by linarith))
  intro q m
  rw [gate,buffer_eq (show (r,q) ∈ S from m),zero_div,min_eq_right zero_le_one]

end
end Tame.Flow
end

/-! ## Intrexagon.SingleStep -/
section

/-!
# An ambient step which fixes the second set pointwise

Use the old stage and a switched stage. Their quotient agrees on
the moving set with the change of stages, fixes the other set,
and moves no point outside the active cylinders. The bound on
vertical displacement adds exactly across successive stages.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn PL
noncomputable section

variable {A B : Set Strip} {u : Z} {d : Speed A B u} {h : Detour d}
  {e r s k V : ℝ} {b : Z → ℝ} {τ : Strip → ℝ}

def Place (h : Detour d) (e : ℝ) (b : Z → ℝ) (r : ℝ) (a : Strip) :=
  h.travel a (stage e b r a.2)

def Step (h : Detour d) (e : ℝ) (b : Z → ℝ) (V r s : ℝ) :=
  ∃ G : Strip ≃ₜ Strip, Made G ∧
    (∀ a ∈ A, G (Place h e b r a) = Place h e b s a) ∧
    (∀ x ∈ B, G x = x) ∧
    (∀ x, b x.2 = e → G x = x) ∧
    (∀ x, dist (G x).1 x.1 ≤ (s-r)*V)

theorem Switchable.place (g : Switchable h e b r s k τ)
    {F : Strip ≃ₜ Strip} (f : Realizes h (switch e b r s τ) F)
    (a : Strip) (m : a ∈ A) : F a = Place h e b s a := by
  apply f.travel
  by_cases ne : b a.2 = e
  · simp [switch,stage,mix,Speed.fall,ne]
  rw [switch,g.onA a m ne]
  simp [stage,mix,Speed.fall]

theorem Switchable.bound (g : Switchable h e b r s k τ)
    (p : Profile u e b) (rs : r ≤ s)
    (v : ∀ z, b z ≠ e → d.v z ≤ V) (nn : 0 ≤ V)
    {F G : Strip ≃ₜ Strip} (f : Realizes h (clock e b r) F)
    (a : Realizes h (switch e b r s τ) G) (x : Strip) :
    dist (G x).1 (F x).1 ≤ (s-r)*V := by
  obtain ⟨q,rfl⟩ := a.onto x
  rw [a.form,f.travel (a := d.liftAt (q,switch e b r s τ q))
    (r := stage e b r q.2) rfl]
  change dist q.1 (q.1 + stage e b (mix r (τ q) s) q.2 * d.v q.2 -
      stage e b r q.2 * d.v q.2) ≤ _
  rw [dist_comm,Real.dist_eq,add_sub_assoc,add_sub_cancel_left,← sub_mul,abs_mul,abs_sub_comm,
    abs_of_nonneg (d.nn _)]
  by_cases near : b q.2 = e
  · simp only [stage,mix,near,sub_self,mul_zero,add_zero,abs_zero,zero_mul]
    exact mul_nonneg (sub_nonneg.mpr rs) nn
  have gap := (mix_gap p.edge.unit (p.unit q.2) r (mix r (τ q) s)).trans
    (mix_small r s (g.unit q))
  rw [Real.dist_eq r s,abs_of_nonpos (sub_nonpos.mpr rs),neg_sub] at gap
  exact mul_le_mul gap (v _ near) (d.nn _) (sub_nonneg.mpr rs)

theorem Switchable.step (g : Switchable h e b r s k τ)
    (p : Profile u e b) (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (rs : r ≤ s) (close : (2*d.M+1)*dist r s ≤ k)
    (v : ∀ z, b z ≠ e → d.v z ≤ V) (nn : 0 ≤ V) : Step h e b V r s := by
  obtain ⟨F,f⟩ := (p.clock d hr).realize h
  obtain ⟨G,a⟩ := (p.switch g.toGate hr hs close).realize h
  refine ⟨F.symm.trans G,f.appr.symm.trans a.appr,?_,?_,?_,?_⟩
  · intro x hx
    have z : F x = Place h e b r x := f.travel rfl
    rw [← z,Homeomorph.trans_apply,F.symm_apply_apply,g.place a x hx]
  · intro x hx
    obtain ⟨y,rfl⟩ := F.surjective x
    obtain ⟨q,rfl⟩ := f.onto y
    rw [Homeomorph.trans_apply,F.symm_apply_apply]
    have z := g.onB q (by rwa [← f.form])
    have eq : switch e b r s τ q = clock e b r q := by simp [switch,z,clock,mix]
    rw [f.form,← eq,a.form]
  · intro x hx
    have old : clock e b r x = e := by simp [clock,stage,mix,hx]
    have new : switch e b r s τ x = e := by simp [switch,stage,mix,hx]
    have l := f.form x
    have n := a.form x
    rw [old,push_fixed h x p.edge.out] at l
    rw [new,push_fixed h x p.edge.out] at n
    rw [Homeomorph.trans_apply,F.symm_apply_eq.mpr l.symm,n]
  intro x
  obtain ⟨y,rfl⟩ := F.surjective x
  rw [Homeomorph.trans_apply,F.symm_apply_apply]
  exact g.bound p rs v nn f a y

end
end Tame.Flow
end

/-! ## Intrexagon.FullPass -/
section

/-!
# From uniform small steps to a complete pass off the fixed line

The bound concerns all points of ambient space, including points
outside the two given sets.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn PL
noncomputable section

variable {A B : Set Strip} {u : Z} {d : Speed A B u} {h : Detour d}
  {e r s k V : ℝ} {b : Z → ℝ}

theorem Step.join (f : Step h e b V r k) (g : Step h e b V k s) : Step h e b V r s := by
  obtain ⟨F,a,p,l,z,v⟩ := f
  obtain ⟨G,c,q,m,w,t⟩ := g
  refine ⟨F.trans G,a.trans c,?_,?_,?_,?_⟩
  · intro x hx
    rw [Homeomorph.trans_apply,p x hx,q x hx]
  · intro x hx
    rw [Homeomorph.trans_apply,l x hx,m x hx]
  · intro x hx
    rw [Homeomorph.trans_apply,z x hx,w x hx]
  intro x
  rw [Homeomorph.trans_apply]
  exact (dist_triangle _ (F x).1 _).trans ((add_le_add (t (F x)) (v x)).trans_eq (by rw [← add_mul,sub_add_sub_cancel]))

theorem segments (P : ℝ → ℝ → Prop) {δ : ℝ} (pos : 0 < δ)
    (basic : ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ 1 → s-r ≤ δ → P r s)
    (join : ∀ r k s, P r k → P k s → P r s) : P 0 1 := by
  have aux (n : ℕ) (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) (le : x ≤ n • δ) : P 0 x := by
    induction n generalizing x with
    | zero =>
      rw [zero_smul] at le
      exact basic _ _ le_rfl h.1 h.2 (by rw [sub_zero]; exact le.trans pos.le)
    | succ n ih =>
      rw [succ_nsmul] at le
      have u := max_le h.1 (sub_le_self x pos.le)
      exact join _ _ _ (ih (max 0 (x-δ)) ⟨le_max_left _ _,u.trans h.2⟩
        (max_le (nsmul_nonneg pos.le n) (sub_le_iff_le_add.mpr le)))
        (basic _ _ (le_max_left _ _) u h.2 (sub_le_comm.mpr (le_max_right _ _)))
  obtain ⟨n,lt⟩ := exists_lt_nsmul pos 1
  exact aux n 1 ⟨zero_le_one,le_rfl⟩ lt.le

theorem Profile.full (p : Profile u e b) (h : Detour d) (ca : IsCompact A) (cb : IsCompact B)
    (v : ∀ z, b z ≠ e → d.v z ≤ V) (nn : 0 ≤ V) : Step h e b V 0 1 := by
  obtain ⟨k,kp,H⟩ := p.gates h ca cb
  have one : 1 ≤ 2*d.M + 1 := le_add_of_nonneg_left (mul_nonneg zero_le_two d.pos.le)
  have pos := zero_lt_one.trans_le one
  refine segments (Step h e b V) (div_pos kp pos) ?_ (fun _ _ _ => Step.join)
  intro r s a rs l close
  have y : dist r s = s-r := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr rs),neg_sub]
  have small : (2*d.M+1)*dist r s ≤ k := by
    rw [y,mul_comm]; exact (le_div_iff₀ pos).mp close
  have c := (le_mul_of_one_le_left dist_nonneg one).trans small
  obtain ⟨τ,g⟩ := H r s ⟨a.trans rs,l⟩ c
  exact g.step p ⟨a,rs.trans l⟩ ⟨a.trans rs,l⟩ rs small v nn

theorem Profile.pass (p : Profile u e b) (h : Detour d) (ca : IsCompact A) (cb : IsCompact B)
    (v : ∀ z, b z ≠ e → d.v z ≤ V) (nn : 0 ≤ V) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧
      (∀ a ∈ A, G (d.fall a e) = h.travel a (b a.2)) ∧
      (∀ x ∈ B, G x = x) ∧
      (∀ x, b x.2 = e → G x = x) ∧
      (∀ x, dist (G x).1 x.1 ≤ V) := by
  obtain ⟨G,a,F,g,z,w⟩ := p.full h ca cb v nn
  refine ⟨G,a,?_,g,z,by simpa using w⟩
  intro x hx
  simpa only [Place,stage,mix,zero_mul,add_zero,one_mul,add_sub_cancel,
    add_sub_cancel_left,h.fixed_time x _ p.edge.out] using F x hx

end
end Tame.Flow
end

/-! ## Intrexagon.LogClock -/
section

/-!
# A common clock for the two passes

Use (1 + cos(log r))/2 at positive radius. Both extreme values are
attained at barriers tending to zero. Cutting off the radius below
and above preserves the estimate needed in the horizontal planes.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Real
noncomputable section

def wave (r : ℝ) := (1+Real.cos (Real.log r))/2

theorem wave_unit (r : ℝ) : wave r ∈ Icc (0:ℝ) 1 := by
  have upper := add_le_add_right (Real.cos_le_one (Real.log r)) (1:ℝ)
  exact ⟨div_nonneg (neg_le_iff_add_nonneg'.mp (Real.neg_one_le_cos _)) zero_le_two,
    (div_le_iff₀ zero_lt_two).mpr (by simpa [one_add_one_eq_two] using upper)⟩

theorem wave_log (x y : ℝ) : dist (wave x) (wave y) ≤ |Real.log x - Real.log y| := by
  rw [Real.dist_eq,wave,wave,← sub_div,add_sub_add_left_eq_sub,abs_div]
  have h := abs_cos_sub_cos_le (Real.log x) (Real.log y)
  rw [abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) one_le_two).trans h

theorem log_gap {x y : ℝ} (a : 0 < x) (b : x ≤ y) :
    x * |Real.log x - Real.log y| ≤ y-x := by
  have p := a.trans_le b
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log a b)),neg_sub,← Real.log_div p.ne' a.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos p a)) a.le
  rwa [mul_sub,mul_div_cancel₀ _ a.ne',mul_one] at h

theorem min_log_gap {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    min x y * |Real.log x - Real.log y| ≤ |x-y| := by
  rcases le_total x y with d|d
  · rw [min_eq_left d,abs_of_nonpos (sub_nonpos.mpr d),neg_sub]
    exact log_gap a d
  rw [min_eq_right d,abs_of_nonneg (sub_nonneg.mpr d),abs_sub_comm]
  exact log_gap b d

def Trim (g : ℝ → ℝ) :=
  ∀ x y, 0 < x → 0 < y → |Real.log (g x) - Real.log (g y)| ≤ |Real.log x - Real.log y|

theorem trim_low {a : ℝ} (p : 0 < a) : Trim (max a) := by
  intro x y hx hy
  rw [Real.strictMonoOn_log.monotoneOn.map_max p hx,Real.strictMonoOn_log.monotoneOn.map_max p hy]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem trim_high {a b : ℝ} (p : 0 < a) (q : 0 < b) :
    Trim (fun x => min b (max a x)) := by
  have l (x : ℝ) := Real.strictMonoOn_log.monotoneOn.map_min (a := b) (b := max a x)
    q (p.trans_le (le_max_left _ _))
  intro x y hx hy
  rw [l x,l y]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) (trim_low p x y hx hy))

theorem Trim.estimate {g : ℝ → ℝ} (h : Trim g) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    y * dist (wave (g x)) (wave (g y)) ≤ 2 * |x-y| := by
  have t : min x y * dist (wave (g x)) (wave (g y)) ≤ |x-y| := by
    rcases (le_min a b).eq_or_lt with z|p
    · rw [← z,zero_mul]
      exact abs_nonneg _
    obtain ⟨px,py⟩ := lt_min_iff.mp p
    exact (mul_le_mul_of_nonneg_left ((wave_log _ _).trans (h _ _ px py)) p.le).trans (min_log_gap px py)
  have bound : dist (wave (g x)) (wave (g y)) ≤ 1 := by
    rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨(sub_le_self _ (wave_unit _).1).trans (wave_unit _).2,
      (sub_le_self _ (wave_unit _).1).trans (wave_unit _).2⟩
  apply (mul_le_mul_of_nonneg_right (le_max_right x y) dist_nonneg).trans
  rw [two_mul]
  refine le_trans ?_ (add_le_add le_rfl t)
  rw [← sub_le_iff_le_add,← sub_mul,← max_sub_min_eq_abs,max_comm y x,min_comm y x]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (min_le_max)) bound

theorem Trim.profile {g : ℝ → ℝ} (h : Trim g) (u : Z) {e : ℝ} (edge : Edge e)
    (c : Continuous g) (p : ∀ x, 0 < g x) {a : ℝ} (pa : 0 < a)
    (lo : ∀ x, x ≤ a → wave (g x) = e) :
    Profile u e (fun z => wave (g (dist z u))) := by
  have d : Continuous (fun z => g (dist z u)) := c.comp (continuous_id.dist continuous_const)
  refine ⟨edge,?_,fun _ => wave_unit _,?_,a,pa,fun z m => le_of_not_gt fun l => m (lo _ l.le)⟩
  · exact (continuous_const.add (Real.continuous_cos.comp (d.log (fun _ => (p _).ne')))).div_const _
  intro x y
  have l := h.estimate (x := dist x u) (y := dist y u) dist_nonneg dist_nonneg
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg).trans
  exact l.trans (mul_le_mul (by norm_num) (abs_dist_sub_le _ _ _) (abs_nonneg _) (by norm_num))

structure Barriers (e : ℝ) where
  r : ℕ → ℝ
  edge : Edge e
  pos : ∀ n, 0 < r n
  anti : StrictAnti r
  zero : Tendsto r atTop (𝓝 0)
  stop : ∀ n, wave (r n) = e

theorem barriers {e : ℝ} (edge : Edge e) : Nonempty (Barriers e) := by
  obtain ⟨a,ha⟩ : ∃ a, (1+Real.cos a)/2 = e := by
    rcases edge with rfl|rfl
    · exact ⟨Real.pi,by simp⟩
    exact ⟨0,by norm_num⟩
  let r (n : ℕ) := Real.exp (a - n*(2*Real.pi))
  have w : 0 < 2*Real.pi := by positivity
  refine ⟨r,edge,fun _ => Real.exp_pos _,?_,?_,?_⟩
  · intro i j ij
    exact Real.exp_lt_exp.mpr (sub_lt_sub_left
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ij) w) _)
  · apply Real.tendsto_exp_atBot.comp
    simpa only [sub_eq_add_neg,Function.comp_def] using tendsto_atBot_add_const_left atTop a
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const w))
  intro n
  unfold r
  rw [wave,Real.log_exp,Real.cos_sub_nat_mul_two_pi,ha]

end
end Tame.Flow
end

/-! ## Intrexagon.DisjointMoves -/
section

/-!
# Gluing an infinite family of disjoint ambient moves

Supports may accumulate. A uniform tail bound for the forward
displacements also controls the inverse displacements, since the
members preserve their own regions.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn PL Function
noncomputable section

structure Separate (S : ℕ → Set Strip) (F : ℕ → Strip ≃ₜ Strip) : Prop where
  dis : Pairwise (Disjoint on S)
  out : ∀ n x, x ∉ S n → F n x = x
  tail : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x, dist (F n x) x < ε

variable {S : ℕ → Set Strip} {F : ℕ → Strip ≃ₜ Strip}
  {i n : ℕ} {x : Strip}

theorem region_preserved {U : Set Strip} {H : Strip ≃ₜ Strip}
    (h : ∀ x, x ∉ U → H x = x) (m : x ∈ U) : H x ∈ U := by
  by_contra n
  apply n
  rwa [H.injective (h _ n)]

namespace Separate

theorem stays (a : Separate S F) (m : x ∈ S i) : F i x ∈ S i :=
  region_preserved (a.out i) m

theorem inv (a : Separate S F) : Separate S (fun i => (F i).symm) := by
  refine ⟨a.dis,fun i x n => (F i).symm_apply_eq.mpr (a.out _ _ n).symm,?_⟩
  intro ε pos
  filter_upwards [a.tail _ pos] with i hi x
  simpa only [Homeomorph.apply_symm_apply,dist_comm] using hi ((F i).symm x)

open Classical in
def unionMap (S : ℕ → Set Strip) (F : ℕ → Strip ≃ₜ Strip) (x : Strip) :=
  if h : ∃ i, x ∈ S i then F h.choose x else x

theorem on_part (a : Separate S F) (m : x ∈ S i) : unionMap S F x = F i x := by
  unfold unionMap
  split
  · rename_i h
    have e : h.choose = i := by_contra fun ne => disjoint_left.mp (a.dis ne) h.choose_spec m
    rw [e]
  · rename_i h; exact (h ⟨i,m⟩).elim

theorem off_parts (S : ℕ → Set Strip) (F : ℕ → Strip ≃ₜ Strip)
    (m : ¬ ∃ i, x ∈ S i) : unionMap S F x = x := by simp [unionMap,m]

theorem undo (a : Separate S F) :
    LeftInverse (unionMap S (fun i => (F i).symm)) (unionMap S F) := by
  intro x
  by_cases h : ∃ i, x ∈ S i
  · obtain ⟨i,m⟩ := h
    rw [a.on_part m,a.inv.on_part (a.stays m),(F i).symm_apply_apply]
  rw [off_parts S F h,off_parts _ _ h]

def Partial (S : ℕ → Set Strip) (F : ℕ → Strip ≃ₜ Strip) (n : ℕ) (G : Strip ≃ₜ Strip) :=
  (∀ i < n, ∀ x ∈ S i, G x = F i x) ∧ (∀ x, (∀ i < n, x ∉ S i) → G x = x)

theorem partial_inv {G : Strip ≃ₜ Strip} (a : Separate S F) (g : Partial S F n G) :
    Partial S (fun i => (F i).symm) n G.symm := by
  refine ⟨?_,fun x h => G.symm_apply_eq.mpr (g.2 x h).symm⟩
  intro i hi x hx
  apply G.symm_apply_eq.mpr
  rw [g.1 i hi _ (a.inv.stays hx),(F i).apply_symm_apply]

theorem finite (a : Separate S F) (ap : ∀ i, Made (F i)) (n : ℕ) :
    ∃ G, Made G ∧ Partial S F n G := by
  induction n with
  | zero =>
    exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
      fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨G,g,p⟩ := ih
    refine ⟨G.trans (F n),g.trans (ap n),?_,?_⟩
    · intro i hi x hx
      rw [Homeomorph.trans_apply]
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
      · rw [p.2 x (fun j jn m => disjoint_left.mp (a.dis jn.ne) m hx)]
      rw [p.1 i lt _ hx]
      exact a.out _ _ (disjoint_left.mp (a.dis lt.ne) (a.stays hx))
    intro x m
    rw [Homeomorph.trans_apply,p.2 x (fun i hi => m i (Nat.lt_succ_of_lt hi)),a.out _ _ (m n (by omega))]

theorem uniform (a : Separate S F) (G : ℕ → Strip ≃ₜ Strip)
    (p : ∀ n, Partial S F n (G n)) :
    TendstoUniformly (fun n => (G n : Strip → Strip)) (unionMap S F) atTop := by
  apply tendstoUniformly_iff.mpr
  intro ε pos
  obtain ⟨N,b⟩ := eventually_atTop.mp (a.tail ε pos)
  filter_upwards [eventually_ge_atTop N] with n hn x
  by_cases k : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := k
    rw [a.on_part hi]
    rcases lt_or_ge i n with l|l
    · rw [(p n).1 _ l x hi,dist_self]
      exact pos
    have no : ∀ j < n, x ∉ S j :=
      fun j jn hj => disjoint_left.mp (a.dis (jn.trans_le l).ne) hj hi
    rw [(p n).2 x no]
    exact b i (hn.trans l) x
  rw [off_parts S F k,(p n).2 x (fun i _ hi => k ⟨i,hi⟩),dist_self]
  exact pos

theorem assemble (a : Separate S F) (ap : ∀ i, Made (F i)) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ (∀ i, ∀ x ∈ S i, H x = F i x) ∧
      ∀ x, (∀ i, x ∉ S i) → H x = x := by
  choose G g p using a.finite ap
  have t := a.uniform G p
  have u := a.inv.uniform (fun n => (G n).symm) (fun n => a.partial_inv (p n))
  let H : Strip ≃ₜ Strip :=
    ⟨⟨unionMap S F,unionMap S (fun n => (F n).symm),a.undo,a.inv.undo⟩,
    t.continuous (Frequently.of_forall fun i => (G i).continuous),
    u.continuous (Frequently.of_forall fun i => (G i).symm.continuous)⟩
  have settled : Settles G H := by
    intro D o b
    by_cases q : ∃ i, ∃ x ∈ D, F i x ≠ x
    · obtain ⟨i,x,d,v⟩ := q
      refine ⟨D ∩ {z | F i z ≠ z},inter_subset_left,o.inter
        (isOpen_ne_fun (F i).continuous continuous_id),⟨x,d,v⟩,?_⟩
      filter_upwards [eventually_gt_atTop i] with n hn z hz
      have m : z ∈ S i := by_contra fun t => hz.2 (a.out i z t)
      exact ((p n).1 i hn z m).trans (a.on_part m).symm
    push Not at q
    refine ⟨D,Subset.rfl,o,b,Eventually.of_forall fun n z hz => ?_⟩
    by_cases k : ∃ i, z ∈ S i
    · obtain ⟨i,hi⟩ := k
      change G n z = unionMap S F z
      rw [a.on_part hi]
      by_cases l : i < n
      · exact (p n).1 i l z hi
      exact ((p n).2 z (fun j e d =>
        disjoint_left.mp (a.dis (e.trans_le (le_of_not_gt l)).ne) d hi)).trans (q i z hz).symm
    exact ((p n).2 z (fun _ _ e => k ⟨_,e⟩)).trans (off_parts S F k).symm
  have hy : Made H := Made.uniform g settled t u
  exact ⟨H,hy,fun _ _ m => a.on_part m,fun _ m => off_parts S F (not_exists.mpr m)⟩

end Separate
end
end Tame.Flow
end

/-! ## Intrexagon.Annuli -/
section

/-!
# Radial regions and their restricted clocks

The zeroth region is the entire outside of the first barrier.
Consecutive barriers delimit the remaining open annuli. Every
positive radius which is not in one of them is a fixed radius.
-/
namespace Tame.Flow.Barriers
open Set Metric Filter Topology Turn Function
noncomputable section
variable {e : ℝ} (b : Barriers e) (u : Z)

def band : ℕ → Set ℝ
  | 0 => Ioi (b.r 0)
  | n+1 => Ioo (b.r (n+1)) (b.r n)

def shell (i : ℕ) : Set Strip := {x | dist x.2 u ∈ b.band i}

theorem lower {i : ℕ} {x : ℝ} (m : x ∈ b.band i) : b.r i < x := by
  cases i
  · exact m
  exact m.1

theorem order {i j : ℕ} (lt : i < j) {x : ℝ} (m : x ∈ b.band j) : x < b.r i := by
  cases j
  · omega
  rename_i j
  exact m.2.trans_le (b.anti.antitone (Nat.le_of_lt_succ lt))

theorem disjoint : Pairwise (Disjoint on b.shell u) := by
  intro i j ne
  apply disjoint_left.mpr
  intro x hi hj
  rcases ne.lt_or_gt with h|h
  · exact (b.lower hi).not_ge (b.order h hj).le
  exact (b.lower hj).not_ge (b.order h hi).le

theorem covers {x : ℝ} (px : 0 < x) (ne : wave x ≠ e) : ∃ i, x ∈ b.band i := by
  have hit : ∃ n, b.r n < x := (b.zero.eventually (gt_mem_nhds px)).exists
  have m := Nat.find_spec hit
  have low := fun i => Nat.find_min hit (m := i)
  generalize hn : Nat.find hit = n at *
  cases n with
  | zero => exact ⟨0,m⟩
  | succ n =>
    have upper : x ≤ b.r n := le_of_not_gt (low n (Nat.lt_succ_self n))
    exact ⟨n+1,m,upper.lt_of_ne (fun eq => ne (eq ▸ b.stop n))⟩

def clip : ℕ → ℝ → ℝ
  | 0 => max (b.r 0)
  | n+1 => fun x => min (b.r n) (max (b.r (n+1)) x)

def localTime (i : ℕ) (p : Z) := wave (b.clip i (dist p u))

theorem inside {i : ℕ} {p : Z} (m : dist p u ∈ b.band i) :
    b.localTime u i p = wave (dist p u) := by
  cases i
  · rw [localTime,clip,max_eq_right (b.lower m).le]
  simp only [localTime,clip,max_eq_right m.1.le,min_eq_right m.2.le]

theorem outside {i : ℕ} {x : ℝ} (m : x ∉ b.band i) : wave (b.clip i x) = e := by
  cases i with
  | zero =>
    rw [clip,max_eq_left (le_of_not_gt m),b.stop]
  | succ i =>
    by_cases a : x ≤ b.r (i+1)
    · simp only [clip,max_eq_left a,min_eq_right (b.anti (Nat.lt_succ_self i)).le,b.stop]
    have bx := le_of_not_gt (fun l => m ⟨lt_of_not_ge a,l⟩)
    simp only [clip,min_eq_left (bx.trans (le_max_right _ _)),b.stop]

theorem profile (i : ℕ) : Profile u e (b.localTime u i) := by
  have h : Trim (b.clip i) := by
    cases i with
    | zero => exact trim_low (b.pos 0)
    | succ i => exact trim_high (b.pos (i+1)) (b.pos i)
  refine h.profile _ b.edge ?_ ?_ (b.pos i) (fun _ a => b.outside (fun m => (b.lower m).not_ge a))
  · cases i <;> simp only [clip] <;> fun_prop
  intro x
  cases i with
  | zero => exact (b.pos 0).trans_le (le_max_left _ _)
  | succ i => exact lt_min (b.pos _) ((b.pos _).trans_le (le_max_left _ _))

end
end Tame.Flow.Barriers
end

/-! ## Intrexagon.PatchAnnuli -/
section

/-!
# Uniform control of the later annular homeomorphisms

For height use the maximum displacement on the closed projected disk.
In the horizontal plane each map preserves its own annulus. Both
bounds tend to zero without any assumption on rates of continuity.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Function PL
noncomputable section

variable {A B : Set Strip} {u : Z} {d : Speed A B u} {e : ℝ}

theorem Barriers.bounds (b : Barriers e) (d : Speed A B u) :
    ∃ V : ℕ → ℝ, (∀ i, 0 ≤ V i) ∧ Tendsto V atTop (𝓝 0) ∧
      ∀ i p, b.localTime u i p ≠ e → d.v p ≤ V i := by
  have maxV (n : ℕ) : ∃ p ∈ closedBall u (b.r n), IsMaxOn d.v (closedBall u (b.r n)) p :=
    (isCompact_closedBall u (b.r n)).exists_isMaxOn ⟨u,mem_closedBall_self (b.pos n).le⟩
      d.cont.continuousOn
  choose p m h using maxV
  let V : ℕ → ℝ
    | 0 => d.M
    | n+1 => d.v (p n)
  refine ⟨V,?_,?_,?_⟩
  · rintro (_|n)
    · exact d.pos.le
    exact d.nn _
  · have cv : Tendsto p atTop (𝓝 u) := by
      apply Metric.tendsto_nhds.mpr
      intro ε pe
      filter_upwards [b.zero.eventually (gt_mem_nhds pe)] with n hn
      exact (mem_closedBall.mp (m n)).trans_lt hn
    have w := (d.cont.tendsto u).comp cv
    rw [d.zero] at w
    exact (tendsto_add_atTop_iff_nat 1).mp (show Tendsto (fun n => V (n+1)) atTop (𝓝 0) from w)
  rintro (_|n) x k
  · exact d.bd _
  have a : dist x u ∈ b.band (n+1) := by_contra (fun ne => k (b.outside ne))
  exact h n (mem_closedBall.mpr a.2.le)

theorem Barriers.separate (b : Barriers e) (u : Z)
    {V : ℕ → ℝ} {F : ℕ → Strip ≃ₜ Strip} (cv : Tendsto V atTop (𝓝 0))
    (out : ∀ i x, b.localTime u i x.2 = e → F i x = x)
    (ht : ∀ i x, dist (F i x).1 x.1 ≤ V i) : Separate (b.shell u) F := by
  have fix (i) (x : Strip) (n : x ∉ b.shell u i) : F i x = x :=
    out i x (b.outside n)
  refine ⟨b.disjoint u,fix,?_⟩
  intro ε pos
  obtain ⟨N,w⟩ := eventually_atTop.mp (b.zero.eventually (gt_mem_nhds (half_pos pos)))
  filter_upwards [eventually_gt_atTop N,cv.eventually (gt_mem_nhds pos)] with i ni vi x
  by_cases m : x ∈ b.shell u i
  · have z := region_preserved (fix i) m
    have a := (b.order ni z).trans_le (le_of_lt (w N le_rfl))
    have c := (b.order ni m).trans_le (le_of_lt (w N le_rfl))
    rw [Prod.dist_eq]
    refine max_lt ((ht i x).trans_lt vi) ?_
    apply (dist_triangle_right _ _ u).trans_lt
    linarith
  rw [fix _ _ m,dist_self]
  exact pos

theorem Barriers.pass (b : Barriers e) (h : Detour d) (ca : IsCompact A) (cb : IsCompact B) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ (∀ x ∈ B, H x = x) ∧
      ∀ a ∈ A, H (d.fall a e) = h.travel a (wave (dist a.2 u)) := by
  obtain ⟨V,nn,cv,bd⟩ := b.bounds d
  choose F g act fix out ht using fun i => (b.profile u i).pass h ca cb (bd i) (nn i)
  have sep := b.separate u cv out ht
  obtain ⟨H,k,onS,off⟩ := sep.assemble g
  refine ⟨H,k,?_,?_⟩
  · intro x hx
    by_cases hit : ∃ i, x ∈ b.shell u i
    · obtain ⟨i,m⟩ := hit
      exact (onS i x m).trans (fix i x hx)
    exact off x (not_exists.mp hit)
  intro a ha
  by_cases hit : ∃ i, dist a.2 u ∈ b.band i
  · obtain ⟨i,m⟩ := hit
    rw [onS i _ (show d.fall a e ∈ b.shell u i from m),act i _ ha,b.inside u m]
  rw [off (d.fall a e) (not_exists.mp hit),← h.fixed_time a e b.edge.out]
  by_cases n : a.2 = u
  · rw [h.fixed_axis _ _ n,h.fixed_axis _ _ n]
  have stop : wave (dist a.2 u) = e :=
    by_contra (fun ne => hit (b.covers (dist_pos.mpr n) ne))
  rw [stop]

theorem Detour.extend (h : Detour d) (ca : IsCompact A) (cb : IsCompact B) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧ (∀ x ∈ B, G x = x) ∧ ∀ a ∈ A, G a = d.fall a 1 := by
  obtain ⟨b₀⟩ := barriers (show Edge 0 from Or.inl rfl)
  obtain ⟨b₁⟩ := barriers (show Edge 1 from Or.inr rfl)
  obtain ⟨F,f,p,x⟩ := b₀.pass h ca cb
  obtain ⟨H,g,q,y⟩ := b₁.pass h ca cb
  refine ⟨F.trans H.symm,f.trans g.symm,?_,?_⟩
  · intro z hz
    rw [Homeomorph.trans_apply,p z hz]
    exact H.symm_apply_eq.mpr (q z hz).symm
  intro a ha
  rw [Homeomorph.trans_apply,H.symm_apply_eq,y a ha]
  simpa only [Speed.fall,zero_mul,sub_zero,Prod.mk.eta] using x a ha

/-- Relative ambient separation by two annular passes. -/
theorem separate_halves (ca : IsCompact A) (cb : IsCompact B) (meet : MeetAt A B u)
    (ord : OrderedAt A B u) (no : NoRay A B) :
    ∃ (G : Strip ≃ₜ Strip) (d : Speed A B u), Made G ∧ (∀ x ∈ B, G x = x) ∧
      (∀ a ∈ A, G a = d.fall a 1) ∧ Stack.Under (G '' A) B := by
  obtain ⟨d⟩ := speed_exists ca cb ord
  obtain ⟨h⟩ := d.detour ca cb meet no
  obtain ⟨G,g,f,m⟩ := h.extend ca cb
  refine ⟨G,d,g,f,m,?_⟩
  have e : EqOn G (fun a => d.fall a 1) A := fun _ a => m _ a
  rw [e.image_eq]
  exact d.end_order ord

end
end Tame.Flow
end

/-! ## Intrexagon.ArcRays -/
section

/-!
# Testing the missing ray on intervals of parameters

The compactness argument includes the new limit point (t,t) of the strict
height test. We only test components which contain a strict pair.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

abbrev Times := ℝ × ℝ

def faults (k : ℝ → Strip) (L t R : ℝ) : Set Times :=
  {w | w ∈ Ico L t ×ˢ Ioc t R ∧ (k w.1).2 = (k w.2).2 ∧ (k w.2).1 < (k w.1).1}

def aiming (k : ℝ → Strip) (n : Z) : Set Times :=
  {w | ∃ a : ℝ, 0 < a ∧ (k w.2).2 = (k w.1).2 + a • n}

def Misses (k : ℝ → Strip) (L t R : ℝ) :=
  ∀ S, IsPreconnected S → S ⊆ insert (t,t) (faults k L t R) →
    ∀ w ∈ S, w ∈ faults k L t R → ∃ n : Dir, S ⊆ (closure (aiming k n.val))ᶜ

structure Track (k : ℝ → Strip) (L t R : ℝ) : Prop where
  lt : L < t
  tr : t < R
  cont : ContinuousOn k (Icc L R)
  inj : InjOn k (Icc L R)

variable {k : ℝ → Strip} {L t R : ℝ}

theorem Track.left (h : Track k L t R) : Icc L t ⊆ Icc L R :=
  Icc_subset_Icc_right h.tr.le

theorem Track.right (h : Track k L t R) : Icc t R ⊆ Icc L R :=
  Icc_subset_Icc_left h.lt.le

theorem Track.meet (h : Track k L t R) :
    MeetAt (k '' Icc L t) (k '' Icc t R) (k t).2 := by
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
  have ji := h.inj (h.right hj) (h.left hi) e
  exact congrArg (fun x => (k x).2) (hi.2.antisymm (hj.1.trans_eq ji))

private theorem reverse_pair {D : Set Times} {F : Times → Pair}
    (cp : IsCompact D) (cf : ContinuousOn F D) (hi : InjOn F D) (ne : D.Nonempty) :
    ∃ g : Pair → Times, ContinuousOn g (F '' D) ∧ LeftInvOn g F D := by
  let : Nonempty D := ne.to_subtype
  let : CompactSpace D := isCompact_iff_compactSpace.mp cp
  let G : D → Pair := fun p => F p.val
  have inj : Injective G := fun p q e => Subtype.ext (hi p.property q.property e)
  have cg : Continuous G := continuousOn_iff_continuous_domRestrict.mp cf
  let j := invFun G
  have cj : ContinuousOn j (F '' D) := by
    apply (cg.isClosedEmbedding inj).isEmbedding.continuousOn_iff.mpr
    apply continuous_id.continuousOn.congr
    rintro _ ⟨p,hp,rfl⟩
    exact congrArg G (leftInverse_invFun inj (⟨p,hp⟩ : D))
  exact ⟨fun x => (j x).val,continuous_subtype_val.comp_continuousOn cj,
    fun {p} hp => congrArg Subtype.val (leftInverse_invFun inj (⟨p,hp⟩ : D))⟩

theorem Track.noRay (h : Track k L t R)
    (order : OrderedAt (k '' Icc L t) (k '' Icc t R) (k t).2)
    (s : Misses k L t R) : NoRay (k '' Icc L t) (k '' Icc t R) := by
  let A := k '' Icc L t
  let B := k '' Icc t R
  let D := Icc L t ×ˢ Icc t R
  let F : Times → Pair := Prod.map k k
  have cp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have cf : ContinuousOn F D := (h.cont.mono h.left).prodMap (h.cont.mono h.right)
  have inj : InjOn F D := by
    intro i mi j mj e
    exact Prod.ext (h.inj (h.left mi.1) (h.left mj.1) (congrArg Prod.fst e))
      (h.inj (h.right mi.2) (h.right mj.2) (congrArg Prod.snd e))
  have tt : (t,t) ∈ D := ⟨⟨h.lt.le,le_rfl⟩,⟨le_rfl,h.tr.le⟩⟩
  obtain ⟨g,cg,inv⟩ := reverse_pair cp cf inj ⟨_,tt⟩
  have rect : A ×ˢ B ⊆ F '' D := by
    rintro ⟨_,_⟩ ⟨⟨i,mi,rfl⟩,⟨j,mj,rfl⟩⟩
    exact ⟨(i,j),⟨mi,mj⟩,rfl⟩
  have sub : closure (bad A B) ⊆ F '' D :=
    closure_minimal (fun _ b => rect b.1) (cp.image_of_continuousOn cf).isClosed
  have weak : closure (bad A B) ⊆
      {x : Pair | x.1.2 = x.2.2} ∩ {x : Pair | x.2.1 ≤ x.1.1} :=
    closure_minimal (fun _ b => ⟨b.2.1,b.2.2.le⟩)
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  have strict (w : Times) (m : w ∈ D) (e : (k w.1).2 = (k w.2).2)
      (l : (k w.2).1 < (k w.1).1) : w ∈ faults k L t R := by
    have a : (k w.1).2 ≠ (k t).2 :=
      fun z => l.not_ge (order _ (mem_image_of_mem _ m.1) _ (mem_image_of_mem _ m.2)
        z (e.symm.trans z))
    exact ⟨⟨⟨m.1.1,m.1.2.lt_of_ne (fun r => a (r ▸ rfl))⟩,
      ⟨m.2.1.lt_of_ne (fun r => a (e.trans (by rw [r]))),m.2.2⟩⟩,e,l⟩
  intro x hx
  let C := connectedComponentIn (closure (bad A B)) x
  have sc : C ⊆ closure (bad A B) := connectedComponentIn_subset _ _
  have ec : IsPreconnected (g '' C) :=
    isPreconnected_connectedComponentIn.image _ (cg.mono (sc.trans sub))
  have incl : g '' C ⊆ insert (t,t) (faults k L t R) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨w,m,rfl⟩ := sub (sc hy)
    rw [inv m]
    obtain ⟨a,b⟩ := weak (sc hy)
    change (k w.2).1 ≤ (k w.1).1 at b
    rcases b.eq_or_lt with eq|l
    · have q : w.1 = w.2 :=
        h.inj (h.left m.1) (h.right m.2) (Prod.ext eq.symm a)
      have wt := m.1.2.antisymm (m.2.1.trans_eq q.symm)
      exact Or.inl (Prod.ext wt (q.symm.trans wt))
    exact Or.inr (strict w m a l)
  have mx : g x ∈ faults k L t R := by
    obtain ⟨w,m,rfl⟩ := rect hx.1
    rw [inv m]
    exact strict w m hx.2.1 hx.2.2
  obtain ⟨n,away⟩ := s _ ec incl _ (mem_image_of_mem g
    (mem_connectedComponentIn (subset_closure hx))) mx
  refine ⟨n,?_⟩
  have bound : closure (along A B n.val) ⊆ F '' (D ∩ closure (aiming k n.val)) := by
    apply closure_minimal _ ((cp.inter_right isClosed_closure).image_of_continuousOn
      (cf.mono inter_subset_left)).isClosed
    intro y hy
    obtain ⟨w,m,rfl⟩ := rect hy.1
    exact ⟨w,⟨m,subset_closure hy.2⟩,rfl⟩
  intro y hy hit
  obtain ⟨w,m,rfl⟩ := bound hit
  have no := away (mem_image_of_mem g hy)
  rw [inv m.1] at no
  exact no m.2

end
end Tame.Flow
end

/-! ## Intrexagon.OpenHalves -/
section

/-!
# Moving the halves into opposite open half spaces

Each projected point stays fixed in the two motions after a suitable
ordering of the central fiber. On either half the only effect on heights
is subtraction of a continuous function of the projection alone.
-/
namespace Tame.Flow
open Set Turn Stack PL
noncomputable section

def LowerBy (k f : ℝ → Strip) (D : Set ℝ) :=
  ∃ r : Z → ℝ, Continuous r ∧ ∀ i ∈ D, f i = ((k i).1 - r (k i).2,(k i).2)

structure OpenHalves (f : ℝ → Strip) (L t R : ℝ) : Prop where
  below : ∀ i ∈ Ico L t, (f i).1 < 0
  zero : (f t).1 = 0
  above : ∀ j ∈ Ioc t R, 0 < (f j).1

variable {k f g : ℝ → Strip} {L t R : ℝ} {D : Set ℝ} {i : ℝ}

theorem LowerBy.fixed (h : LowerBy k f D) (m : i ∈ D) : (f i).2 = (k i).2 := by
  obtain ⟨r,_,e⟩ := h
  rw [e i m]

theorem LowerBy.before (h : LowerBy k f D) (mi : i ∈ D) {j} (mj : j ∈ D)
    (same : (k i).2 = (k j).2) : (f i).1 < (f j).1 ↔ (k i).1 < (k j).1 := by
  obtain ⟨r,_,e⟩ := h
  rw [e i mi,e j mj]
  simp only [same,sub_lt_sub_iff_right]

theorem LowerBy.of_eq (h : LowerBy k f D) (e : EqOn k g D) : LowerBy g f D := by
  obtain ⟨r,c,a⟩ := h
  exact ⟨r,c,fun i m => by rw [← e m]; exact a i m⟩

theorem Track.split (h : Track k L t R)
    (o : OrderedAt (k '' Icc L t) (k '' Icc t R) (k t).2)
    (m : Misses k L t R) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧ OpenHalves (G ∘ k) L t R ∧
      LowerBy k (G ∘ k) (Icc L t) ∧ LowerBy k (G ∘ k) (Icc t R) := by
  let A := k '' Icc L t
  let B := k '' Icc t R
  have ca : IsCompact A := isCompact_Icc.image_of_continuousOn (h.cont.mono h.left)
  have cb : IsCompact B := isCompact_Icc.image_of_continuousOn (h.cont.mono h.right)
  have at' : k t ∈ A := mem_image_of_mem k (right_mem_Icc.mpr h.lt.le)
  have bt : k t ∈ B := mem_image_of_mem k (left_mem_Icc.mpr h.tr.le)
  obtain ⟨G,d,ag,b,a,u⟩ := separate_halves ca cb h.meet o (h.noRay o m)
  have gt : k t ∈ G '' A := ⟨_,at',b _ bt⟩
  obtain ⟨r,cr,s⟩ := Stack.pair (ca.image G.continuous) cb ⟨_,gt⟩ ⟨_,bt⟩ u
  obtain ⟨H,ah,w⟩ := Stack.fiber_map (fun _ => 1) (-r) continuous_const cr.neg (fun _ => one_pos)
  have step (x : Strip) : H x = (x.1 - r x.2,x.2) := by rw [w,one_mul,Pi.neg_apply,sub_eq_add_neg]
  have left (i) (mi : i ∈ Ico L t) : G (k i) ∉ B := by
    rintro ⟨j,mj,e⟩
    have ij := h.inj (h.right mj) (h.left (Ico_subset_Icc_self mi)) (G.injective
      ((b _ (mem_image_of_mem k mj)).trans e))
    exact mi.2.not_ge (mj.1.trans_eq ij)
  have right (j) (mj : j ∈ Ioc t R) : k j ∉ G '' A := by
    rintro ⟨_,⟨i,mi,rfl⟩,e⟩
    have ij := h.inj (h.left mi) (h.right (Ioc_subset_Icc_self mj)) (G.injective
      (e.trans (b _ (mem_image_of_mem k (Ioc_subset_Icc_self mj))).symm))
    exact mj.1.not_ge (ij.symm.le.trans mi.2)
  refine ⟨G.trans H,ag.trans ah,⟨?_,?_,?_⟩,⟨d.v+r,d.cont.add cr,?_⟩,⟨r,cr,?_⟩⟩
  · intro i mi
    rw [Function.comp_apply,Homeomorph.trans_apply,step]
    exact sub_neg.mpr (s.lt_left (mem_image_of_mem G (mem_image_of_mem k
      (Ico_subset_Icc_self mi))) (left i mi))
  · rw [Function.comp_apply,Homeomorph.trans_apply,b _ bt,step]
    exact sub_eq_zero.mpr (s.touch gt bt).symm
  · intro j mj
    have mb : k j ∈ B := mem_image_of_mem k (Ioc_subset_Icc_self mj)
    rw [Function.comp_apply,Homeomorph.trans_apply,b _ mb,step]
    exact sub_pos.mpr (s.lt_right mb (right j mj))
  · intro i mi
    rw [Function.comp_apply,Homeomorph.trans_apply,step,a _ (mem_image_of_mem k mi)]
    simp only [Speed.fall,one_mul,Pi.add_apply,sub_add_eq_sub_sub]
  intro j mj
  rw [Function.comp_apply,Homeomorph.trans_apply,b _ (mem_image_of_mem k mj),step]

end
end Tame.Flow
end

/-! ## Intrexagon.Placed -/
section

/-!
# Four marks, a transverse mark and a viewer

The coordinates of a finite mark are (1,x,z,y), with height z and
transverse coordinate y. The viewer has only its height entry nonzero.
After stretching the transverse coordinate, the extra mark tends
projectively to the positive transverse direction.
-/
namespace Tame.Placed
open Minor Matrix
noncomputable section

def mark (x z y : ℝ) : Row := ![1,x,z,y]
def eye : Row := ![0,0,1,0]
def off : Row := ![0,0,0,1]

/-- Expand along the height column. Each coefficient depends only on the projected marks. -/
def planarMinor (A B C : Row) := triple (A 0) (A 1) (A 3)
  (B 0) (B 1) (B 3) (C 0) (C 1) (C 3)

theorem by_height (A B C D : Row) :
    volume A B C D =
      A 2 * planarMinor B C D - B 2 * planarMinor A C D + C 2 * planarMinor A B D - D 2 * planarMinor A B C := by
  let R : Rows := ![A,B,C,D,A,B]
  change volume (R 0) (R 1) (R 2) (R 3) = _
  rw [← four,m,Matrix.det_succ_column _ 2,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1:ℝ)^2*A 2*planarMinor B C D + (-1:ℝ)^3*B 2*planarMinor A C D +
    (-1:ℝ)^4*C 2*planarMinor A B D + (-1:ℝ)^5*D 2*planarMinor A B C = _
  norm_num [sub_eq_add_neg]

def interp (θ c d : ℝ) := (1-θ)*d+θ*c

structure Setup (θ ρ a b c d : ℝ) : Prop where
  left : 0 < θ
  mid : θ < ρ
  right : ρ < 1
  above : interp θ c d < b
  below : a < interp ρ c d

/-- B is below the displaced line DC in the transverse coordinate.
A is above, with a quantitative restriction from the heights. -/
structure First (θ ρ a b c d α β γ ν : ℝ) : Prop where
  lower : β < interp θ γ ν
  upper : interp ρ γ ν < α
  gap : (α-interp ρ γ ν)*(b-interp θ c d) < (interp θ γ ν-β)*(interp ρ c d-a)

/-- A and B are both below the displaced line DC with a strict ordering. -/
structure Second (θ ρ α β γ ν : ℝ) : Prop where
  lower : β < interp θ γ ν
  upper : α < interp ρ γ ν
  gap : (1-θ)*(interp ρ γ ν-α) < (1-ρ)*(interp θ γ ν-β)

def firstRows (θ ρ a b c d α β γ ν : ℝ) : Rows :=
  ![mark ρ a α,mark θ b β,off,mark 1 c γ,mark 0 d ν,eye]
def secondRows (θ ρ a b c d α β γ ν : ℝ) : Rows :=
  ![mark ρ a α,off,mark θ b β,mark 1 c γ,mark 0 d ν,eye]

variable {θ ρ a b c d α β γ ν : ℝ}

/-- Subtract the line through the marks at 0 and 1 in both coordinates.
Directions at infinity are unchanged. -/
def baseline (c d γ ν : ℝ) : Row →ₗ[ℝ] Row :=
  let proj (i : Fin 4) : Row →ₗ[ℝ] ℝ := LinearMap.proj i
  let line (u v : ℝ) := (proj 0 - proj 1).smulRight v + (proj 1).smulRight u
  LinearMap.pi ![proj 0, proj 1, proj 2 - line c d, proj 3 - line γ ν]

theorem baseline_mark (c d γ ν x z y : ℝ) :
    baseline c d γ ν (mark x z y) = mark x (z-interp x c d) (y-interp x γ ν) := by
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem baseline_infty (c d γ ν s t : ℝ) : baseline c d γ ν ![0,0,s,t] = ![0,0,s,t] := by
  have zero (x a b : ℝ) : x-((0-0)*a+0*b) = x := by simp
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl,rfl,zero s d c,zero t ν γ⟩

/-- Both orders of the transverse point use the same four offsets
after putting the two reference marks on the horizontal line. -/
private theorem readings (θ ρ G H R U : ℝ) :
    minors (firstRows θ ρ (-H) G 0 0 U (-R) 0 0) =
      (-R,-U,-(R*H-U*G),-1,-(1-θ),-θ,-G,-(1-ρ),-(ρ-θ)) ∧
    minors (secondRows θ ρ (-H) G 0 0 U (-R) 0 0) =
      (1,-U,H,R,1-θ,θ,G,(1-ρ)*R-(1-θ)*(-U),ρ-θ) := by
  simp [minors,base,four,firstRows,secondRows]
  simp [by_height,planarMinor,triple,mark,off,eye]
  repeat' apply And.intro
  all_goals ring

private theorem normalize (θ ρ a b c d α β γ ν : ℝ) :
    let R := interp θ γ ν - β
    let U := α - interp ρ γ ν
    let G := b - interp θ c d
    let H := interp ρ c d - a
    (Test (firstRows θ ρ (-H) G 0 0 U (-R) 0 0) → Test (firstRows θ ρ a b c d α β γ ν)) ∧
    (Test (secondRows θ ρ (-H) G 0 0 U (-R) 0 0) → Test (secondRows θ ρ a b c d α β γ ν)) := by
  intro R U G H
  let F := baseline c d γ ν
  have eye' : F eye = eye := baseline_infty c d γ ν 1 0
  have off' : F off = off := baseline_infty c d γ ν 0 1
  have a' : F (mark ρ a α) = mark ρ (-H) U := by rw [neg_sub]; exact baseline_mark ..
  have b' : F (mark θ b β) = mark θ G (-R) := by rw [neg_sub]; exact baseline_mark ..
  have c' : F (mark 1 c γ) = mark 1 0 0 := by simp [F,baseline_mark,interp]
  have d' : F (mark 0 d ν) = mark 0 0 0 := by simp [F,baseline_mark,interp]
  constructor <;> intro h
  · apply h.pull F (fun _ => 1) (fun _ => one_pos)
    simp only [one_smul,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨a'.symm,b'.symm,off'.symm,c'.symm,d'.symm,eye'.symm⟩
  apply h.pull F (fun _ => 1) (fun _ => one_pos)
  simp only [one_smul,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨a'.symm,off'.symm,b'.symm,c'.symm,d'.symm,eye'.symm⟩

theorem First.test (p : Setup θ ρ a b c d) (u : First θ ρ a b c d α β γ ν) :
    Test (firstRows θ ρ a b c d α β γ ν) := by
  apply (normalize θ ρ a b c d α β γ ν).1
  apply test_expansion (-1) (readings θ ρ (b-interp θ c d) (interp ρ c d-a)
    (interp θ γ ν-β) (α-interp ρ γ ν)).1 <;> rw [neg_one_mul,neg_neg]
  exacts [sub_pos.mpr u.lower,sub_pos.mpr u.upper,sub_pos.mpr u.gap,one_pos,
    sub_pos.mpr (p.mid.trans p.right),p.left,sub_pos.mpr p.above,sub_pos.mpr p.right,sub_pos.mpr p.mid]

theorem Second.test (p : Setup θ ρ a b c d) (u : Second θ ρ α β γ ν) :
    Test (secondRows θ ρ a b c d α β γ ν) := by
  apply (normalize θ ρ a b c d α β γ ν).2
  apply test_expansion 1 (readings θ ρ (b-interp θ c d) (interp ρ c d-a)
    (interp θ γ ν-β) (α-interp ρ γ ν)).2 <;> simp only [one_mul,neg_sub]
  exacts [one_pos,sub_pos.mpr u.upper,sub_pos.mpr p.below,
    sub_pos.mpr u.lower,sub_pos.mpr (p.mid.trans p.right),p.left,sub_pos.mpr p.above,
    sub_pos.mpr u.gap,sub_pos.mpr p.mid]

end
end Tame.Placed
end

/-! ## Intrexagon.Horizontal -/
section

/-!
# The in-plane part of a four-mark placement

A point (x,z) represents the row (1,x,z,0). A viewer (s,e) stands for
(e,-s,1,0). Changing to this viewer induces the tilt below. We make no
connectedness assumption on the sets of allowed marks.
-/
namespace Tame.Horizontal
open Set Filter Topology
noncomputable section

abbrev Pt := ℝ × ℝ
def den (t a : Pt) := 1 - t.2 * a.2
def num (t a : Pt) := a.1 + t.1 * a.2
def turn (t a : Pt) := num t a / den t a
def height (t a : Pt) := a.2 / den t a
def area (c d a : Pt) := (c.1-d.1)*(a.2-d.2) - (a.1-d.1)*(c.2-d.2)
def precedes (t a b : Pt) := num t a * den t b < num t b * den t a

structure Order (t a b c d : Pt) : Prop where
  pa : 0 < den t a
  pb : 0 < den t b
  pc : 0 < den t c
  pd : 0 < den t d
  db : precedes t d b
  ba : precedes t b a
  ac : precedes t a c

structure Good (t a b c d : Pt) : Prop extends Order t a b c d where
  low : area c d a < 0
  high : 0 < area c d b

def Solved (V A B C D : Set Pt) := ∃ t ∈ V, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, Good t a b c d

/-- The viewer can attain every sufficiently small positive shear
while keeping the other coordinate within any prescribed tolerance. -/
structure Pivot (V : Set Pt) : Prop where
  initial : (0,0) ∈ V
  right : ∀ U ∈ 𝓝 (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ e ∈ U, (s,e) ∈ V

def Movable (A : Set Pt) (a : Pt) :=
  (∃ᶠ y in 𝓝 a, y ∈ A ∧ y.1 < a.1) ∧ (∃ᶠ y in 𝓝 a, y ∈ A ∧ a.1 < y.1)

def rich (p q r s : Prop) := (p ∧ q ∧ r) ∨ (p ∧ q ∧ s) ∨ (p ∧ r ∧ s) ∨ (q ∧ r ∧ s)

variable {a b c d t : Pt}

theorem Order.chain (h : Order t a b c d) :
    turn t d < turn t b ∧ turn t b < turn t a ∧ turn t a < turn t c :=
  ⟨(div_lt_div_iff₀ h.pd h.pb).mpr h.db,(div_lt_div_iff₀ h.pb h.pa).mpr h.ba,
    (div_lt_div_iff₀ h.pa h.pc).mpr h.ac⟩

@[simp] theorem at_origin (a b c d : Pt) :
    Order (0,0) a b c d ↔ d.1 < b.1 ∧ b.1 < a.1 ∧ a.1 < c.1 := by
  constructor
  · intro h
    simpa [turn,num,den] using h.chain
  · rintro ⟨x,y,z⟩
    constructor <;> simp [den,num,precedes,x,y,z]

theorem transform (pc : 0 < den t c) (pd : 0 < den t d) (pa : 0 < den t a) :
    area (turn t c,height t c) (turn t d,height t d) (turn t a,height t a) =
      area c d a / (den t c * den t d * den t a) := by
  unfold area turn height
  dsimp only
  field_simp
  unfold den num
  ring

def relative (t c d a : Pt) := (turn t a-turn t d)/(turn t c-turn t d)

theorem Good.setup (h : Good t a b c d) :
    Placed.Setup (relative t c d b) (relative t c d a)
      (height t a) (height t b) (height t c) (height t d) := by
  obtain ⟨db,ba,ac⟩ := h.toOrder.chain
  have cd := sub_pos.mpr ((db.trans ba).trans ac)
  have lo := (transform h.pc h.pd h.pa).trans_lt
    (div_neg_of_neg_of_pos h.low (mul_pos (mul_pos h.pc h.pd) h.pa))
  have hi := (transform h.pc h.pd h.pb).trans_gt
    (div_pos h.high (mul_pos (mul_pos h.pc h.pd) h.pb))
  simp only [area] at lo hi
  unfold relative
  constructor
  · exact div_pos (sub_pos.mpr db) cd
  · exact (div_lt_div_iff_of_pos_right cd).mpr (by linarith only [ba])
  · exact (div_lt_one cd).mpr (by linarith only [ac])
  · unfold Placed.interp
    field_simp
    linarith only [hi]
  · unfold Placed.interp
    field_simp
    linarith only [lo]

section
variable {ι : Type} {l : Filter ι} {t' a' b' c' d' : ι → Pt}

theorem area_lim (cc : Tendsto c' l (𝓝 c)) (cd : Tendsto d' l (𝓝 d))
    (ca : Tendsto a' l (𝓝 a)) :
    Tendsto (fun i => area (c' i) (d' i) (a' i)) l (𝓝 (area c d a)) :=
  ((cc.fst_nhds.sub cd.fst_nhds).mul (ca.snd_nhds.sub cd.snd_nhds)).sub
    ((ca.fst_nhds.sub cd.fst_nhds).mul (cc.snd_nhds.sub cd.snd_nhds))

theorem Order.lim (h : Order t a b c d)
    (ct : Tendsto t' l (𝓝 t)) (ca : Tendsto a' l (𝓝 a)) (cb : Tendsto b' l (𝓝 b))
    (cc : Tendsto c' l (𝓝 c)) (cd : Tendsto d' l (𝓝 d)) :
    ∀ᶠ i in l, Order (t' i) (a' i) (b' i) (c' i) (d' i) := by
  have dn {x : Pt} {u : ι → Pt} (e : Tendsto u l (𝓝 x)) :
      Tendsto (fun i => den (t' i) (u i)) l (𝓝 (den t x)) :=
    tendsto_const_nhds.sub (ct.snd_nhds.mul e.snd_nhds)
  have nm {x : Pt} {u : ι → Pt} (e : Tendsto u l (𝓝 x)) :
      Tendsto (fun i => num (t' i) (u i)) l (𝓝 (num t x)) :=
    e.fst_nhds.add (ct.fst_nhds.mul e.snd_nhds)
  filter_upwards [(dn ca).eventually (lt_mem_nhds h.pa),(dn cb).eventually (lt_mem_nhds h.pb),
    (dn cc).eventually (lt_mem_nhds h.pc),(dn cd).eventually (lt_mem_nhds h.pd),
    ((nm cd).mul (dn cb)).eventually_lt ((nm cb).mul (dn cd)) h.db,
    ((nm cb).mul (dn ca)).eventually_lt ((nm ca).mul (dn cb)) h.ba,
    ((nm ca).mul (dn cc)).eventually_lt ((nm cc).mul (dn ca)) h.ac] with i p q r s x y z
  exact ⟨p,q,r,s,x,y,z⟩

end
end
end Tame.Horizontal
end

/-! ## Intrexagon.Flip -/
section

/-!
# Symmetry of horizontal placements

Exchange the two interleaving pairs and negate the two target coordinates.
The viewer keeps its horizontal parameter and negates its other parameter.
-/
namespace Tame.Horizontal
open Filter Topology Set
noncomputable section

def rev (t : Pt) : Pt := (t.1,-t.2)
def reflected (V : Set Pt) : Set Pt := rev ⁻¹' V
def reflectedMark (A : Set Pt) : Set Pt := (fun y : Pt => -y) ⁻¹' A

variable {V A B C D : Set Pt} {a b c d t : Pt}

@[simp] theorem den_rev (t a : Pt) : den (rev t) (-a) = den t a := by simp [den,rev]
@[simp] theorem num_rev (t a : Pt) : num (rev t) (-a) = -num t a := by
  simp [num,rev]; ring
@[simp] theorem precedes_rev (t a b : Pt) :
    precedes (rev t) (-a) (-b) ↔ precedes t b a := by simp [precedes]
@[simp] theorem area_rev (c d a : Pt) : area (-d) (-c) (-a) = -area c d a := by
  simp [area]; ring

theorem Good.reverse (h : Good t a b c d) : Good (rev t) (-b) (-a) (-d) (-c) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa using h.pb
  · simpa using h.pa
  · simpa using h.pd
  · simpa using h.pc
  · simpa using h.ac
  · simpa using h.ba
  · simpa using h.db
  · simpa using h.high
  · simpa using h.low

theorem Solved.unreverse (h : Solved (reflected V) (reflectedMark B)
    (reflectedMark A) (reflectedMark D) (reflectedMark C)) :
    Solved V A B C D := by
  obtain ⟨t,ht,b,hb,a,ha,d,hd,c,hc,g⟩ := h
  exact ⟨rev t,ht,-a,ha,-b,hb,-c,hc,-d,hd,g.reverse⟩

theorem Pivot.reverse (v : Pivot V) : Pivot (reflected V) := by
  refine ⟨by simpa [reflected,rev] using v.initial,?_⟩
  intro U h
  have ng : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  filter_upwards [v.right _ (ng h)] with s hs
  obtain ⟨e,he,p⟩ := hs
  exact ⟨-e,he,by simpa [reflected,rev] using p⟩

theorem neg_mem (h : a ∈ A) : -a ∈ reflectedMark A := by simpa [reflectedMark] using h

theorem Movable.reverse (h : Movable A a) : Movable (reflectedMark A) (-a) := by
  have ng : Tendsto (fun y : Pt => -y) (𝓝 a) (𝓝 (-a)) := continuous_neg.tendsto _
  constructor
  · rw [frequently_iff]
    intro U hU
    obtain ⟨y,uy,hy⟩ := frequently_iff.mp h.2 (ng hU)
    exact ⟨-y,uy,neg_mem hy.1,by simpa using hy.2⟩
  · rw [frequently_iff]
    intro U hU
    obtain ⟨y,uy,hy⟩ := frequently_iff.mp h.1 (ng hU)
    exact ⟨-y,uy,neg_mem hy.1,by simpa using hy.2⟩

end
end Tame.Horizontal
end

/-! ## Intrexagon.Tilt -/
section

/-!
# Breaking a common horizontal value by a viewer adjustment

Prescribe a fixed strict order after rescaling by the viewer parameter.
The first mark may belong to a closed set with gaps. After making this
move we can use a much smaller displacement of the second or fourth mark.
-/
namespace Tame.Horizontal
open Filter Topology Set
noncomputable section

variable {V A B C D : Set Pt} {a b c d s e h : ℝ}

theorem Pivot.choose (v : Pivot V) (m : Movable A (0,a)) (ph : 0 < h)
    {P : Pt × ℝ → Prop} (p : ∀ᶠ y in 𝓝 ((0,a), (0:ℝ)), P y) :
    ∃ y ∈ A, 0 < y.1 ∧ ∃ e, (y.1/h,e) ∈ V ∧ P (y,e) := by
  obtain ⟨U,u,W,w,sub⟩ := mem_nhds_prod_iff.mp p
  have ht : Tendsto (fun y : Pt => y.1/h) (𝓝 (0,a)) (𝓝 0) := by
    simpa using (continuous_fst.tendsto ((0,a) : Pt)).div_const h
  have reach := ht.eventually (eventually_nhdsWithin_iff.mp (v.right W w))
  obtain ⟨y,⟨ym,yp⟩,yu,r⟩ := (m.2.and_eventually ((eventually_mem_set.mpr u).and reach)).exists
  obtain ⟨e,ew,ev⟩ := r (div_pos yp ph)
  exact ⟨y,ym,yp,e,ev,sub ⟨yu,ew⟩⟩

def enlarge (s : ℝ) (x : Pt) : Pt := (s*x.1,x.2)

private theorem scale_prec {a b : Pt} (ps : 0 < s) (h : precedes (1,e) a b) :
    precedes (s,e) (enlarge s a) (enlarge s b) := by
  simpa [precedes,enlarge,den,num,← mul_add,mul_assoc] using mul_lt_mul_of_pos_left h ps

private theorem scale_order {a b c d : Pt} (ps : 0 < s) (o : Order (1,e) a b c d) :
    Order (s,e) (enlarge s a) (enlarge s b) (enlarge s c) (enlarge s d) :=
  ⟨o.pa,o.pb,o.pc,o.pd,scale_prec ps o.db,scale_prec ps o.ba,scale_prec ps o.ac⟩

private theorem tilted (v : Pivot V) (m : Movable A (0,a)) (db : d < b)
    (bc : b < c) (ac : a < c) :
    ∃ t ∈ V, ∃ x ∈ A, Order t x (0,b) (0,c) (0,d) ∧ area (0,c) (0,d) x < 0 := by
  obtain ⟨h,lo,hi⟩ := exists_between (show max 0 (b-a) < c-a by
    rw [max_lt_iff]; constructor <;> linarith only [bc,ac])
  obtain ⟨ph,bh⟩ := max_lt_iff.mp lo
  have ord : Order (1,0) (h,a) (0,b) (0,c) (0,d) := by
    constructor <;> simp [precedes,num,den] <;> linarith only [db,bh,hi]
  have lim : ∀ᶠ y in 𝓝 (((0,a) : Pt),(0:ℝ)), Order (1,y.2) (h,y.1.2) (0,b) (0,c) (0,d) := by
    exact ord.lim (tendsto_const_nhds.prodMk_nhds tendsto_id.snd_nhds)
      (tendsto_const_nhds.prodMk_nhds tendsto_id.fst_nhds.snd_nhds)
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  obtain ⟨x,hx,px,e,ev,oy⟩ := v.choose m ph lim
  refine ⟨_,ev,x,hx,?_,?_⟩
  · simpa [enlarge,div_mul_cancel₀ _ ph.ne'] using
      scale_order (div_pos px ph) oy
  · simpa [area] using mul_pos px (sub_pos.mpr (db.trans bc))

theorem pivot_left (v : Pivot V) (ma : Movable A (0,a)) (bb : (0,b) ∈ B) (cc : (0,c) ∈ C)
    (dd : (0,d) ∈ D) (m : Movable B (0,b) ∨ Movable D (0,d))
    (db : d < b) (bc : b < c) (ac : a < c) : Solved V A B C D := by
  obtain ⟨t,ht,x,hx,o,lo⟩ := tilted v ma db bc ac
  rcases m with mb | md
  · have lim : ∀ᶠ y in 𝓝 ((0,b) : Pt), Order t x y (0,c) (0,d) :=
      o.lim tendsto_const_nhds tendsto_const_nhds tendsto_id
        tendsto_const_nhds tendsto_const_nhds
    obtain ⟨y,⟨hy,ny⟩,oy⟩ := (mb.1.and_eventually lim).exists
    refine ⟨t,ht,x,hx,y,hy,_,cc,_,dd,oy,lo,?_⟩
    simpa [area] using mul_neg_of_neg_of_pos ny (sub_pos.mpr (db.trans bc))
  · have lim : ∀ᶠ y in 𝓝 ((0,d) : Pt), Order t x (0,b) (0,c) y ∧ area (0,c) y x < 0 :=
      (o.lim tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
        tendsto_const_nhds tendsto_id).and
      ((area_lim tendsto_const_nhds tendsto_id tendsto_const_nhds).eventually (gt_mem_nhds lo))
    obtain ⟨y,⟨hy,py⟩,oy,low⟩ := (md.2.and_eventually lim).exists
    refine ⟨t,ht,x,hx,_,bb,_,cc,y,hy,oy,low,?_⟩
    change 0 < y.1 at py
    simp only [area]
    linarith only [mul_pos py (sub_pos.mpr bc)]

end
end Tame.Horizontal
end

/-! ## Intrexagon.Fixed -/
section

/-!
# Fixed viewer constructions

The outer height case requires only the desired horizontal order. If one
of the marked points cannot move and the heights are interleaved, two
small perturbations on the same side suffice after a first, larger one.
-/
namespace Tame.Horizontal
open Filter Topology Set
noncomputable section

variable {V A B C D : Set Pt} {a b c d : ℝ}

theorem fixed_left (v : Pivot V) (aa : (0,a) ∈ A)
    (mb : Movable B (0,b)) (mc : Movable C (0,c)) (md : Movable D (0,d))
    (ad : a < d) (db : d < b) : Solved V A B C D := by
  obtain ⟨x,⟨hx,xp⟩⟩ := mc.2.exists
  change 0 < x.1 at xp
  have lo : area x (0,d) (0,a) < 0 := by
    simpa [area] using mul_neg_of_pos_of_neg xp (sub_neg.mpr ad)
  have hi : 0 < area x (0,d) (0,b) := by
    simpa [area] using mul_pos xp (sub_pos.mpr db)
  have lim : ∀ᶠ y in 𝓝 ((0,d) : Pt), area x y (0,a) < 0 ∧ 0 < area x y (0,b) :=
    ((area_lim tendsto_const_nhds tendsto_id tendsto_const_nhds).eventually
      (gt_mem_nhds lo)).and
    ((area_lim tendsto_const_nhds tendsto_id tendsto_const_nhds).eventually
      (lt_mem_nhds hi))
  obtain ⟨y,⟨hy,yn⟩,ly,iy⟩ := (md.1.and_eventually lim).exists
  have lim' : ∀ᶠ z in 𝓝 ((0,b) : Pt), y.1 < z.1 ∧ 0 < area x y z :=
    ((continuous_fst.tendsto ((0,b) : Pt)).eventually (lt_mem_nhds yn)).and
    ((area_lim tendsto_const_nhds tendsto_const_nhds tendsto_id).eventually (lt_mem_nhds iy))
  obtain ⟨z,⟨hz,zn⟩,yz,iz⟩ := (mb.1.and_eventually lim').exists
  exact ⟨_,v.initial,_,aa,z,hz,x,hx,y,hy,(at_origin ..).mpr ⟨yz,zn,xp⟩,ly,iz⟩

/-- A horizontal perturbation of either sign in any small neighborhood. -/
def Free (A : Set Pt) (x : ℝ) :=
  (∀ r < x, ∃ u ∈ A, r < u.1 ∧ u.1 < x) ∧
  (∀ r > x, ∃ u ∈ A, x < u.1 ∧ u.1 < r)

theorem Movable.free {p : Pt} (m : Movable A p) {U : Set Pt} (hu : U ∈ 𝓝 p) :
    Free (A ∩ U) p.1 := by
  constructor
  · intro r hr
    obtain ⟨y,⟨hy,ny⟩,ym,ry⟩ := (m.1.and_eventually ((eventually_mem_set.mpr hu).and
      ((continuous_fst.tendsto p).eventually (lt_mem_nhds hr)))).exists
    exact ⟨y,⟨hy,ym⟩,ry,ny⟩
  · intro r hr
    obtain ⟨y,⟨hy,py⟩,ym,yr⟩ := (m.2.and_eventually ((eventually_mem_set.mpr hu).and
      ((continuous_fst.tendsto p).eventually (gt_mem_nhds hr)))).exists
    exact ⟨y,⟨hy,ym⟩,py,yr⟩

private theorem sort (aa : (0,a) ∈ A) (bb : (0,b) ∈ B)
    (cc : (0,c) ∈ C) (dd : (0,d) ∈ D)
    (m : rich (Free A 0) (Free B 0) (Free C 0) (Free D 0)) :
    ∃ w ∈ A, ∃ x ∈ B, ∃ y ∈ C, ∃ z ∈ D, z.1 < x.1 ∧ x.1 < w.1 ∧ w.1 < y.1 := by
  rcases m with ⟨ma,mb,mc⟩|⟨ma,mb,md⟩|⟨ma,mc,md⟩|⟨mb,mc,md⟩
  · obtain ⟨y,hy,yp,_⟩ := mc.2 _ one_pos
    obtain ⟨w,hw,wp,wy⟩ := ma.2 _ yp
    obtain ⟨x,hx,xp,xw⟩ := mb.2 _ wp
    exact ⟨_,hw,_,hx,_,hy,_,dd,xp,xw,wy⟩
  · obtain ⟨z,hz,_,zn⟩ := md.1 (-1) (by norm_num)
    obtain ⟨x,hx,zx,xn⟩ := mb.1 _ zn
    obtain ⟨w,hw,xw,wn⟩ := ma.1 _ xn
    exact ⟨_,hw,_,hx,_,cc,_,hz,zx,xw,wn⟩
  · obtain ⟨z,hz,_,zn⟩ := md.1 (-1) (by norm_num)
    obtain ⟨y,hy,yp,_⟩ := mc.2 _ one_pos
    obtain ⟨w,hw,wp,wy⟩ := ma.2 _ yp
    exact ⟨_,hw,_,bb,_,hy,_,hz,zn,wp,wy⟩
  · obtain ⟨z,hz,_,zn⟩ := md.1 (-1) (by norm_num)
    obtain ⟨x,hx,zx,xn⟩ := mb.1 _ zn
    obtain ⟨y,hy,yp,_⟩ := mc.2 _ one_pos
    exact ⟨_,aa,_,hx,_,hy,_,hz,zx,xn,yp⟩

theorem rich.map {p q r s p' q' r' s' : Prop}
    (m : rich p q r s) (fp : p → p') (fq : q → q') (fr : r → r') (fs : s → s') :
    rich p' q' r' s' := by
  unfold rich at *
  tauto

theorem outer (v : Pivot V) (aa : (0,a) ∈ A) (bb : (0,b) ∈ B)
    (cc : (0,c) ∈ C) (dd : (0,d) ∈ D)
    (m : rich (Movable A (0,a)) (Movable B (0,b)) (Movable C (0,c)) (Movable D (0,d)))
    (ac : a < c) (ad : a < d) (cb : c < b) (db : d < b) : Solved V A B C D := by
  obtain ⟨l,al,lcd⟩ := exists_between (lt_min ac ad)
  obtain ⟨r,cdr,rb⟩ := exists_between (max_lt cb db)
  have lu : {u : Pt | u.2 < l} ∈ 𝓝 ((0,a) : Pt) :=
    (continuous_snd.tendsto _).eventually (gt_mem_nhds al)
  have ru : {u : Pt | r < u.2} ∈ 𝓝 ((0,b) : Pt) :=
    (continuous_snd.tendsto _).eventually (lt_mem_nhds rb)
  obtain ⟨lc,ld⟩ := lt_min_iff.mp lcd
  obtain ⟨cr,dr⟩ := max_lt_iff.mp cdr
  have cu : {u : Pt | l < u.2 ∧ u.2 < r} ∈ 𝓝 ((0,c) : Pt) :=
    (continuous_snd.tendsto _).eventually (Ioo_mem_nhds lc cr)
  have du : {u : Pt | l < u.2 ∧ u.2 < r} ∈ 𝓝 ((0,d) : Pt) :=
    (continuous_snd.tendsto _).eventually (Ioo_mem_nhds ld dr)
  obtain ⟨w,⟨hw,wl⟩,x,⟨hx,rx⟩,y,⟨hy,ly,yr⟩,z,⟨hz,lz,zr⟩,zx,xw,wy⟩ :=
    sort (mem_inter aa (mem_of_mem_nhds lu)) (mem_inter bb (mem_of_mem_nhds ru))
      (mem_inter cc (mem_of_mem_nhds cu)) (mem_inter dd (mem_of_mem_nhds du))
      (m.map (fun f => f.free lu) (fun f => f.free ru)
        (fun f => f.free cu) (fun f => f.free du))
  refine ⟨_,v.initial,w,hw,x,hx,y,hy,z,hz,(at_origin ..).mpr ⟨zx,xw,wy⟩,?_,?_⟩
  · unfold area
    linarith only [mul_pos (sub_pos.mpr wy) (sub_pos.mpr (lt_trans wl lz)),
      mul_pos (sub_pos.mpr (zx.trans xw)) (sub_pos.mpr (lt_trans wl ly))]
  · unfold area
    linarith only [mul_pos (sub_pos.mpr (xw.trans wy)) (sub_pos.mpr (lt_trans zr rx)),
      mul_pos (sub_pos.mpr zx) (sub_pos.mpr (lt_trans yr rx))]

end
end Tame.Horizontal
end

/-! ## Intrexagon.Arrange -/
section

/-!
# Horizontal placement in a plane of viewpoints

For a single ray the two given height orders are a < c and d < b.
Every mark except possibly one can vary to both sides on its prescribed
set. The two-ray case only requires one movable mark on each ray.
-/
namespace Tame.Horizontal
open Set Filter Topology
noncomputable section

variable {V A B C D : Set Pt} {a b c d x y : ℝ}

private theorem pivot_right (v : Pivot V) (mb : Movable B (0,b)) (aa : (0,a) ∈ A)
    (cc : (0,c) ∈ C) (dd : (0,d) ∈ D) (m : Movable A (0,a) ∨ Movable C (0,c))
    (ac : a < c) (da : d < a) (db : d < b) : Solved V A B C D := by
  apply Solved.unreverse
  exact pivot_left (a := -b) (b := -a) (c := -d) (d := -c) v.reverse
    (by simpa using mb.reverse) (by simpa using neg_mem aa) (by simpa using neg_mem dd)
    (by simpa using neg_mem cc)
    (by simpa using m.imp Movable.reverse Movable.reverse)
    (neg_lt_neg ac) (neg_lt_neg da) (neg_lt_neg db)

private theorem fixed_right (v : Pivot V) (bb : (0,b) ∈ B)
    (ma : Movable A (0,a)) (mc : Movable C (0,c)) (md : Movable D (0,d))
    (cb : c < b) (ac : a < c) : Solved V A B C D := by
  apply Solved.unreverse
  exact fixed_left (a := -b) (b := -a) (c := -d) (d := -c) v.reverse
    (by simpa using neg_mem bb) (by simpa using ma.reverse) (by simpa using md.reverse)
    (by simpa using mc.reverse) (neg_lt_neg cb) (neg_lt_neg ac)

/-- The common-ray statement does not require any intervals in the four
sets. The only intermediate values used belong to the set of viewers. -/
theorem same (v : Pivot V) (aa : (0,a) ∈ A) (bb : (0,b) ∈ B)
    (cc : (0,c) ∈ C) (dd : (0,d) ∈ D)
    (m : rich (Movable A (0,a)) (Movable B (0,b)) (Movable C (0,c)) (Movable D (0,d)))
    (ac : a < c) (db : d < b) (ad : a ≠ d) (bc : b ≠ c) : Solved V A B C D := by
  have bd : Movable B (0,b) ∨ Movable D (0,d) := by unfold rich at m; tauto
  have ca : Movable A (0,a) ∨ Movable C (0,c) := by unfold rich at m; tauto
  rcases bc.lt_or_gt with bc|cb
  · by_cases ma : Movable A (0,a)
    · exact pivot_left v ma bb cc dd bd db bc ac
    obtain ⟨mb,mc,md⟩ : Movable B (0,b) ∧ Movable C (0,c) ∧ Movable D (0,d) := by
      unfold rich at m; tauto
    rcases ad.lt_or_gt with ad|da
    · exact fixed_left v aa mb mc md ad db
    · exact pivot_right v mb aa cc dd ca ac da db
  · rcases ad.lt_or_gt with ad|da
    · exact outer v aa bb cc dd m ac ad cb db
    by_cases mb : Movable B (0,b)
    · exact pivot_right v mb aa cc dd ca ac da db
    obtain ⟨ma,mc,md⟩ : Movable A (0,a) ∧ Movable C (0,c) ∧ Movable D (0,d) := by
      unfold rich at m; tauto
    exact fixed_right v bb ma mc md cb ac

private theorem split {u w : Pt} (wu : w.1 = u.1) (ua : u ∈ A) (wc : w ∈ C)
    (m : Movable A u ∨ Movable C w) :
    ∃ᶠ p in 𝓝 (u,w), p.1 ∈ A ∧ p.2 ∈ C ∧ p.1.1 < p.2.1 := by
  rw [frequently_iff]
  intro W h
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp h
  rcases m with ma|mc
  · obtain ⟨z,hz,za,zu⟩ := frequently_iff.mp ma.1 hu
    exact ⟨(z,w),sub ⟨hz,mem_of_mem_nhds hv⟩,za,wc,zu.trans_eq wu.symm⟩
  · obtain ⟨z,hz,zc,wz⟩ := frequently_iff.mp mc.2 hv
    exact ⟨(u,z),sub ⟨mem_of_mem_nhds hu,hz⟩,ua,zc,wu.symm.trans_lt wz⟩

/-- Two rays. Orient the horizontal parameter so that x is larger. -/
theorem different (v : (0,0) ∈ V) (aa : (x,a) ∈ A) (bb : (y,b) ∈ B)
    (cc : (x,c) ∈ C) (dd : (y,d) ∈ D)
    (m₁ : Movable A (x,a) ∨ Movable C (x,c)) (m₂ : Movable D (y,d) ∨ Movable B (y,b))
    (yx : y < x) (ac : a < c) (db : d < b) : Solved V A B C D := by
  let p : Pt × Pt := ((x,a),(x,c))
  let q : Pt × Pt := ((y,d),(y,b))
  have lo : area p.2 q.1 p.1 < 0 := by
    unfold area p q
    dsimp only
    linarith only [mul_pos (sub_pos.mpr yx) (sub_pos.mpr ac)]
  have hi : 0 < area p.2 q.1 q.2 := by
    simpa [area,p,q] using mul_pos (sub_pos.mpr yx) (sub_pos.mpr db)
  have hp : ∀ᶠ z in 𝓝 p, y < z.1.1 ∧ area z.2 q.1 z.1 < 0 ∧ 0 < area z.2 q.1 q.2 :=
    (tendsto_id.fst_nhds.fst_nhds.eventually (lt_mem_nhds yx)).and
      (((area_lim tendsto_id.snd_nhds tendsto_const_nhds tendsto_id.fst_nhds).eventually
        (gt_mem_nhds lo)).and
      ((area_lim tendsto_id.snd_nhds tendsto_const_nhds tendsto_const_nhds).eventually
        (lt_mem_nhds hi)))
  obtain ⟨u,⟨ua,uc,ul⟩,yu,low,high⟩ := ((split (u := (x,a)) (w := (x,c)) rfl aa cc m₁).and_eventually hp).exists
  have hq : ∀ᶠ z in 𝓝 q, z.2.1 < u.1.1 ∧ area u.2 z.1 u.1 < 0 ∧ 0 < area u.2 z.1 z.2 :=
    (tendsto_id.snd_nhds.fst_nhds.eventually (gt_mem_nhds yu)).and
      (((area_lim tendsto_const_nhds tendsto_id.fst_nhds tendsto_const_nhds).eventually
        (gt_mem_nhds low)).and
      ((area_lim tendsto_const_nhds tendsto_id.fst_nhds tendsto_id.snd_nhds).eventually
        (lt_mem_nhds high)))
  obtain ⟨w,⟨wd,wb,wl⟩,wu,l,h⟩ := ((split (u := (y,d)) (w := (y,b)) rfl dd bb m₂).and_eventually hq).exists
  exact ⟨_,v,_,ua,_,wb,_,uc,_,wd,(at_origin ..).mpr ⟨wl,wu,ul⟩,l,h⟩

end
end Tame.Horizontal
end

/-! ## OrderedHex -/
section

/-! # Reading a hexagon in either cyclic orientation -/
namespace Tame
noncomputable section

/-- Checking the five consecutive inequalities suffices in either direction. -/
theorem six_increasing {u : Fin 6 → ℝ}
    (a : u 0 < u 1) (b : u 1 < u 2) (c : u 2 < u 3) (d : u 3 < u 4) (e : u 4 < u 5) :
    StrictMono u := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> assumption

theorem six_decreasing {u : Fin 6 → ℝ}
    (a : u 1 < u 0) (b : u 2 < u 1) (c : u 3 < u 2) (d : u 4 < u 3) (e : u 5 < u 4) :
    StrictAnti u := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  fin_cases i <;> assumption

namespace Directions

private theorem ordered_forward {K : Knot} {a u v w z d : ℝ}
    (ord : a < u ∧ u < v ∧ v < w ∧ w < z ∧ z < d ∧ d < a + 1)
    (h : Minor.Certified ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d]) :
    Minor.HasCertificate K := by
  obtain ⟨au,uv,vw,wz,zd,da⟩ := ord
  let t := ![a,u,v,w,z,d]
  have mono : StrictMono t := six_increasing au uv vw wz zd
  have verts : K.curve ∘ t =
      ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d] := by
    funext i
    fin_cases i <;> rfl
  rw [← verts] at h
  exact Minor.of_cyclic K t mono da h

/-- An ordered trefoil in either orientation on a lifted turn gives a trefoil
at increasing times in the standard period. -/
theorem ordered_hex {K : Knot} {a u v w z d : ℝ}
    (ord : (a < u ∧ u < v ∧ v < w ∧ w < z ∧ z < d ∧ d < a + 1) ∨
           (a < d ∧ d < z ∧ z < w ∧ w < v ∧ v < u ∧ u < a + 1))
    (h : Minor.Certified ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d]) :
    Minor.HasCertificate K := by
  rcases ord with fwd | rev
  · exact ordered_forward fwd h
  · apply ordered_forward rev
    have verts : ![K.curve a,K.curve d,K.curve z,K.curve w,K.curve v,K.curve u] =
        fun i => ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d] (-i) := by
      funext i
      fin_cases i <;> rfl
    rw [verts]
    exact h.reverse

end Directions
end
end Tame
end

/-! ## Intrexagon.Sight -/
section

/-!
# A line of sight and a transverse chord

The two moving marks use parameters on the original embedded circle.
-/
namespace Tame.Sight
open Filter Set Topology
noncomputable section

/-- Six specified parameters in the given cyclic order. -/
def Six (K : Knot) (a b x c d p : ℝ) : Prop :=
  a < b ∧ b < x ∧ x < c ∧ c < d ∧ d < p ∧ p < a+1 ∧
    Minor.Certified ![K.curve a,K.curve b,K.curve x,K.curve c,K.curve d,K.curve p]

variable {K : Knot} {a b x c d p : ℝ}

theorem Six.inscribed (h : Six K a b x c d p) : Minor.HasCertificate K := by
  obtain ⟨ab,bx,xc,cd,dp,pa,hex⟩ := h
  exact Directions.ordered_hex (.inl ⟨ab,bx,xc,cd,dp,pa⟩) hex

end
end Tame.Sight
end

/-! ## Intrexagon.RowTrack -/
section

/-!
# Six moving marks in a common projective chart

A row can represent the viewpoint in any of the six slots.
The last source point need not be the chosen projective origin.
Two successive marks can have the same limiting parameter if the
approximating times have strict order.
-/
namespace Tame.Placed
def ray (K : Knot) (p : ℝ) (t : ℝ) : Space := K.curve t - K.curve p

end Tame.Placed

namespace Tame.Level
open Set Filter Topology Matrix Minor Placed Sight
noncomputable section

structure Track (K : Knot) (p : ℝ) (F : ℕ → Hom) (t : ℝ) (r : Row) where
  u : ℕ → ℝ
  w : ℕ → ℝ
  time : Tendsto u atTop (𝓝 t)
  pos : ∀ i, 0 < w i
  limit : Tendsto (fun i => F i (w i,w i • Placed.ray K p (u i))) atTop (𝓝 r)

namespace Track
variable {K : Knot} {p : ℝ} {F : ℕ → Hom} {t v : ℝ} {A B : Row}

def Earlier (a : Track K p F t A) (b : Track K p F v B) : Prop :=
  ∀ᶠ i in atTop, a.u i < b.u i

theorem earlier (a : Track K p F t A) (b : Track K p F v B) (h : t < v) : a.Earlier b :=
  a.time.eventually_lt b.time h

def next (a : Track K p F t A) : Track K p F (t+1) A where
  u i := a.u i + 1
  w := a.w
  time := a.time.add_const 1
  pos := a.pos
  limit := by
    apply a.limit.congr'
    exact Eventually.of_forall fun i => by simp only [Placed.ray,K.periodic (a.u i)]

def map (a : Track K p F t A) (f : Row →ₗ[ℝ] Row) :
    Track K p (fun i => f.comp (F i)) t (f A) where
  u := a.u
  w := a.w
  time := a.time
  pos := a.pos
  limit := (f.continuous_of_finiteDimensional.tendsto A).comp a.limit

/-- The projective origin can occupy any slot in the six-row test. -/
def origin (K : Knot) (p : ℝ) (view : ∀ i, F i (1,0) = eye) : Track K p F p eye where
  u _ := p
  w _ := 1
  time := tendsto_const_nhds
  pos _ := one_pos
  limit := by
    apply (tendsto_const_nhds (x := eye)).congr'
    exact Eventually.of_forall fun i => by simp only [Placed.ray,sub_self,smul_zero,view]

variable {i j k l m n : ℝ} {C D E G : Row}

theorem finish (a : Track K p F i A) (b : Track K p F j B) (c : Track K p F k C)
    (d : Track K p F l D) (e : Track K p F m E) (g : Track K p F n G)
    (ab : a.Earlier b) (bc : b.Earlier c) (cd : c.Earlier d) (de : d.Earlier e)
    (eg : e.Earlier g) (gi : n < i+1) (test : Test ![A,B,C,D,E,G]) :
    Minor.HasCertificate K := by
  let v x := ![K.curve (a.u x),K.curve (b.u x),K.curve (c.u x),K.curve (d.u x),
    K.curve (e.u x),K.curve (g.u x)]
  let w x := ![a.w x,b.w x,c.w x,d.w x,e.w x,g.w x]
  let S (x : ℕ) : Rows := fun y => F x (w x y,w x y • (v x y - K.curve p))
  have limits : ∀ y, (∀ x, 0 < w x y) ∧ Tendsto (fun x => S x y) atTop (𝓝 (![A,B,C,D,E,G] y)) := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨⟨a.pos,a.limit⟩, ⟨b.pos,b.limit⟩, ⟨c.pos,c.limit⟩, ⟨d.pos,d.limit⟩,
      ⟨e.pos,e.limit⟩, ⟨g.pos,g.limit⟩⟩
  have cs : Tendsto S atTop (𝓝 ![A,B,C,D,E,G]) :=
    tendsto_pi_nhds.mpr fun y => (limits y).2
  obtain ⟨x,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    (ab.and (bc.and (cd.and (de.and (eg.and
      ((g.time.eventually_lt (a.time.add_const 1) gi).and (cs.eventually test.stable))))))).exists
  exact Six.inscribed (K := K) (a := a.u x) (b := b.u x) (x := c.u x)
    (c := d.u x) (d := e.u x) (p := g.u x) ⟨h₁,h₂,h₃,h₄,h₅,h₆,
      h₇.projective (v := v x) (K.curve p) (F x) (w x) (fun y => (limits y).1 x) (fun _ => rfl)⟩

end Track
end
end Tame.Level
end

/-! ## Intrexagon.Reach -/
section

/-!
# From five limiting rows to an inscription

The rows may have vanishing first coordinate in the limit. Only the
source parameters, a common sequence of linear maps and positive weights
for each mark enter the argument. The sixth parameter is fixed.
-/
namespace Tame.Placed
open Filter Topology Matrix Minor Sight Level
noncomputable section

def Reach (K : Knot) (p : ℝ) (F : ℕ → Hom) (t : ℝ) (R : Row) : Prop :=
  Nonempty (Track K p F t R)

variable {K : Knot} {p a b x c d : ℝ} {F : ℕ → Hom} {A B X C D : Row}

theorem Reach.reindex (h : Reach K p F a A) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Reach K p (F ∘ k) a A := by
  obtain ⟨T⟩ := h
  exact ⟨T.u ∘ k,T.w ∘ k,T.time.comp hk,fun i => T.pos (k i),T.limit.comp hk⟩

/-- The first two limiting times may agree, with strict order on the tracks. -/
def Pair (K : Knot) (p : ℝ) (F : ℕ → Hom) (a b : ℝ) (A B : Row) : Prop :=
  ∃ U : Track K p F a A, ∃ V : Track K p F b B, U.Earlier V

theorem Pair.inscribed
    (bx : b < x) (xc : x < c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (pair : Pair K p F a b A B) (hx : Reach K p F x X)
    (hc : Reach K p F c C) (hd : Reach K p F d D) (view : ∀ i, F i (1,0) = eye)
    (test : Test ![A,B,X,C,D,eye]) : Minor.HasCertificate K := by
  obtain ⟨U,V,uv⟩ := pair
  obtain ⟨W⟩ := hx
  obtain ⟨Y⟩ := hc
  obtain ⟨Z⟩ := hd
  let P := Track.origin K p view
  exact U.finish V W Y Z P uv (V.earlier W bx) (W.earlier Y xc)
    (Y.earlier Z cd) (Z.earlier P dp) pa test

theorem Reach.inscribed
    (ab : a < b) (bx : b < x) (xc : x < c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (ha : Reach K p F a A) (hb : Reach K p F b B) (hx : Reach K p F x X)
    (hc : Reach K p F c C) (hd : Reach K p F d D) (view : ∀ i, F i (1,0) = eye)
    (test : Test ![A,B,X,C,D,eye]) : Minor.HasCertificate K := by
  obtain ⟨U⟩ := ha
  obtain ⟨V⟩ := hb
  exact Pair.inscribed bx xc cd dp pa ⟨U,V,U.earlier V ab⟩ hx hc hd view test

end
end Tame.Placed
end

/-! ## Intrexagon.Approach -/
section

/-!
# Prescribing a one-sided displacement at a mark

There is no local monotonicity assumption. A positive or negative germ is
sufficient for arbitrarily small target values of that sign. We can also
leave the mark fixed. This is used with the linear normal coordinate
before division by the projective denominator.
-/
namespace Tame.Placed
open Filter Topology Set Metric
noncomputable section

def Plus (g : ℝ → ℝ) (t : ℝ) := ∃ᶠ u in 𝓝 t, 0 < g u
def Minus (g : ℝ → ℝ) (t : ℝ) := ∃ᶠ u in 𝓝 t, g u < 0

def Can (g : ℝ → ℝ) (t v : ℝ) := (0 < v → Plus g t) ∧ (v < 0 → Minus g t)

variable {g : ℝ → ℝ} {t v : ℝ}

theorem Can.zero (g : ℝ → ℝ) (t : ℝ) : Can g t 0 := by simp [Can]
theorem Plus.can (p : Plus g t) (h : 0 < v) : Can g t v :=
  ⟨fun _ => p,fun e => (not_lt.mpr h.le e).elim⟩
theorem Minus.can (m : Minus g t) (h : v < 0) : Can g t v :=
  ⟨fun e => (not_lt.mpr h.le e).elim,fun _ => m⟩

theorem Can.mul_pos {x : ℝ} (h : Can g t v) (hp : 0 < x) : Can g t (x*v) :=
  ⟨fun e => h.1 ((mul_pos_iff_of_pos_left hp).mp e),
    fun e => h.2 (lt_of_not_ge fun z => (not_lt.mpr (mul_nonneg hp.le z)) e)⟩

/-- On a connected time interval a zero and a strict value of the
prescribed sign suffice for all small displacements of that sign. -/
theorem signed_hit {S : Set ℝ} (conn : IsPreconnected S) (ht : t ∈ S)
    (g₀ : g t = 0) (cg : Continuous g) {x σ : ℝ} (hx : x ∈ S)
    (p : 0 < σ*g x) (q : 0 < σ*v)
    {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0)) (pos : ∀ i, 0 < δ i) :
    ∀ᶠ i in atTop, ∃ u ∈ S, u ≠ t ∧ g u = δ i * v := by
  have c : Continuous (fun y => σ*g y) := continuous_const.mul cg
  have lim : Tendsto (fun i => σ*(δ i*v)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (small.mul_const v).const_mul σ
  filter_upwards [lim.eventually (gt_mem_nhds p)] with i hi
  have lo : σ*g t < σ*(δ i*v) := by
    rw [g₀,mul_zero,mul_left_comm]
    exact mul_pos (pos i) q
  obtain ⟨u,hu,e⟩ := conn.intermediate_value ht hx c.continuousOn ⟨lo.le,hi.le⟩
  exact ⟨u,hu,fun h => lo.ne (h ▸ e),mul_left_cancel₀ (left_ne_zero_of_mul p.ne') e⟩

private theorem inside (g₀ : g t = 0) (cg : Continuous g) (h : Can g t v)
    {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0)) (pos : ∀ i, 0 < δ i)
    {V : Set ℝ} (hv : V ∈ 𝓝 t) :
    ∀ᶠ i in atTop, δ i * v ∈ g '' V := by
  obtain ⟨a,b,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  have win := Ioo_mem_nhds ht.1 ht.2
  by_cases z : v = 0
  · exact Eventually.of_forall fun i => ⟨t,sub ht,by rw [z,mul_zero,g₀]⟩
  have witness : ∃ u ∈ Ioo a b, 0 < v*g u := by
    rcases lt_or_gt_of_ne z with neg|pos'
    · obtain ⟨u,m,s⟩ := frequently_iff.mp (h.2 neg) win
      exact ⟨u,m,mul_pos_of_neg_of_neg neg s⟩
    obtain ⟨u,m,s⟩ := frequently_iff.mp (h.1 pos') win
    exact ⟨u,m,mul_pos pos' s⟩
  obtain ⟨u,m,w⟩ := witness
  filter_upwards [signed_hit isPreconnected_Ioo ht g₀ cg m w (mul_self_pos.mpr z) small pos]
    with i ⟨y,my,_,e⟩
  exact ⟨y,sub my,e⟩

theorem Can.approach (h : Can g t v) (g₀ : g t = 0) (cg : Continuous g)
    {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0)) (pos : ∀ i, 0 < δ i) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧ ∀ᶠ i in atTop, g (u i) = δ i * v := by
  let M (i) := g ⁻¹' ({δ i * v} : Set ℝ)
  have ex (i) : ∃ a : ℝ, (M i).Nonempty →
      a ∈ M i ∧ infDist t (M i) = dist t a := by
    by_cases ne : (M i).Nonempty
    · obtain ⟨a,ha,e⟩ := (isClosed_singleton.preimage cg).exists_infDist_eq_dist ne t
      exact ⟨a,fun _ => ⟨ha,e⟩⟩
    exact ⟨t,fun hn => (ne hn).elim⟩
  choose u best using ex
  refine ⟨u,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε e
    filter_upwards [inside g₀ cg h small pos (ball_mem_nhds t e)] with i hi
    obtain ⟨a,ha,eq⟩ := hi
    have m : a ∈ M i := eq
    rw [dist_comm,← (best i ⟨a,m⟩).2]
    exact (infDist_le_dist_of_mem m).trans_lt (by simpa [mem_ball,dist_comm] using ha)
  · filter_upwards [inside g₀ cg h small pos univ_mem] with i hi
    obtain ⟨a,_,eq⟩ := hi
    exact (best i ⟨a,eq⟩).1

end
end Tame.Placed
end

/-! ## Intrexagon.Displace -/
section

/-!
# All eight sign choices at the four displaced marks

Write R for the positive amount by which B falls short of the line DC,
and u for the signed amount by which A exceeds that line divided by R.
A single linear system handles both placements of the extra mark.
-/
namespace Tame.Placed
open Filter Topology Set
noncomputable section

def Available₁ (g : ℝ → ℝ) (A B C D : ℝ) :=
  (Plus g D ∨ Minus g B) ∧ (Plus g A ∨ Minus g C)

def Available₂ (g : ℝ → ℝ) (A B C D : ℝ) :=
  (Plus g D ∧ (Plus g A ∨ Minus g C)) ∨ (Minus g B ∧ (Minus g A ∨ Plus g C))

def Moves (g : ℝ → ℝ) (A B C D α β γ ν : ℝ) :=
  Can g A α ∧ Can g B β ∧ Can g C γ ∧ Can g D ν

variable {θ ρ a b c d u A B C D : ℝ} {g : ℝ → ℝ}

private theorem solve (p : Setup θ ρ a b c d) (pu : 0 < 1-ρ+(1-θ)*u)
    (h : (Plus g D ∧ (Plus g A ∨ Minus g C)) ∨
      (Minus g B ∧ (Can g A u ∨ Can g C (-u)))) :
    ∃ α β γ ν, Moves g A B C D α β γ ν ∧
      β < interp θ γ ν ∧ α - interp ρ γ ν = u * (interp θ γ ν - β) := by
  have pθ := p.left
  have pρ := pθ.trans p.mid
  have dθ := sub_pos.mpr (p.mid.trans p.right)
  have pv : 0 < ρ+θ*u := by
    apply pos_of_mul_pos_right _ dθ.le
    linarith only [mul_pos pθ pu,p.mid]
  rcases h with ⟨pd,pa|mc⟩|⟨mb,ca|cc⟩
  · refine ⟨1-ρ+(1-θ)*u,0,0,1,
      ⟨pa.can pu,Can.zero _ _,Can.zero _ _,pd.can one_pos⟩,?_,?_⟩
    · simpa [interp] using dθ
    · unfold interp; ring
  · refine ⟨0,0,-(1-ρ+(1-θ)*u),ρ+θ*u,
      ⟨Can.zero _ _,Can.zero _ _,mc.can (neg_neg_of_pos pu),pd.can pv⟩,?_,?_⟩
    · unfold interp; linarith only [p.mid]
    · unfold interp; ring
  · refine ⟨u,-1,0,0,⟨ca,mb.can (by norm_num),Can.zero _ _,Can.zero _ _⟩,?_,?_⟩
    · simp [interp]
    · unfold interp; ring
  · refine ⟨0,-(ρ+θ*u),-u,0,
      ⟨Can.zero _ _,mb.can (neg_neg_of_pos pv),cc,Can.zero _ _⟩,?_,?_⟩
    · unfold interp; linarith only [pρ]
    · unfold interp; ring

private theorem small {G H : ℝ} (g : 0 < G) (h : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ * G < H := by
  obtain ⟨δ,pδ,lt⟩ := exists_between (div_pos h g)
  exact ⟨δ,pδ,(lt_div_iff₀ g).mp lt⟩

theorem Available₁.choose (p : Setup θ ρ a b c d) (h : Available₁ g A B C D) :
    ∃ α β γ ν, Moves g A B C D α β γ ν ∧ First θ ρ a b c d α β γ ν := by
  obtain ⟨δ,pδ,lt⟩ := small (sub_pos.mpr p.above) (sub_pos.mpr p.below)
  have pu := add_pos (sub_pos.mpr p.right)
    (mul_pos (sub_pos.mpr (p.mid.trans p.right)) pδ)
  have q : (Plus g D ∧ (Plus g A ∨ Minus g C)) ∨
      (Minus g B ∧ (Can g A δ ∨ Can g C (-δ))) := by
    rcases h with ⟨pd|mb,ac⟩
    · exact Or.inl ⟨pd,ac⟩
    · exact Or.inr ⟨mb,ac.imp (fun pa => pa.can pδ)
        (fun mc => mc.can (neg_neg_of_pos pδ))⟩
  obtain ⟨α,β,γ,ν,m,lo,eq⟩ := solve p pu q
  have pr := sub_pos.mpr lo
  refine ⟨α,β,γ,ν,m,lo,sub_pos.mp (eq.symm ▸ mul_pos pδ pr),?_⟩
  rw [eq,mul_comm δ,mul_assoc]
  exact mul_lt_mul_of_pos_left lt pr

theorem Available₂.choose (p : Setup θ ρ a b c d) (h : Available₂ g A B C D) :
    ∃ α β γ ν, Moves g A B C D α β γ ν ∧ Second θ ρ α β γ ν := by
  obtain ⟨δ,pδ,lt⟩ := small (sub_pos.mpr (p.mid.trans p.right)) (sub_pos.mpr p.right)
  have pu : 0 < 1-ρ+(1-θ)*(-δ) := by linarith only [lt]
  have q : (Plus g D ∧ (Plus g A ∨ Minus g C)) ∨
      (Minus g B ∧ (Can g A (-δ) ∨ Can g C (- -δ))) := by
    rcases h with l|⟨mb,ac⟩
    · exact Or.inl l
    · exact Or.inr ⟨mb,ac.imp (fun ma => ma.can (neg_neg_of_pos pδ))
        (fun pc => pc.can (by simpa using pδ))⟩
  obtain ⟨α,β,γ,ν,m,lo,eq⟩ := solve p pu q
  have pr := sub_pos.mpr lo
  have rev : interp ρ γ ν - α = δ * (interp θ γ ν - β) := by linarith only [eq]
  refine ⟨α,β,γ,ν,m,lo,sub_pos.mp (rev.symm ▸ mul_pos pδ pr),?_⟩
  rw [rev,← mul_assoc,mul_comm _ δ]
  exact mul_lt_mul_of_pos_right lt pr

end
end Tame.Placed
end

/-! ## Intrexagon.Camera -/
section

/-!
# A projective chart with transverse rescaling

Only the denominators at the four marks in the plane have to be positive.
We use fixed weights at those marks. Thus no division by a coordinate
of a nearby point is necessary.
-/
namespace Tame.Placed
open Filter Topology Matrix Minor
noncomputable section

structure Camera where
  L : Space →L[ℝ] ℝ
  X : Space →L[ℝ] ℝ
  Y : Space →L[ℝ] ℝ

def signal (J : Camera) (K : Knot) (p : ℝ) := J.Y ∘ ray K p
def scale (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
theorem scale_pos (i) : 0 < scale i := by unfold scale; positivity
theorem scale_small : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem scale_tendsto {f : ℕ → ℝ} {b : ℝ} (h : ∀ n, dist (f n) b < scale n) :
    Tendsto f atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  exact (scale_small.eventually (gt_mem_nhds pos)).mono fun n hn => (h n).trans hn

def Camera.stretch (J : Camera) (i : ℕ) : Hom :=
  let coord (f : Space →L[ℝ] ℝ) := f.toLinearMap.comp (LinearMap.snd ℝ ℝ Space)
  LinearMap.pi ![coord J.L,coord J.X,LinearMap.fst ℝ ℝ Space,(scale i)⁻¹ • coord J.Y]

theorem Camera.stretch_apply (J : Camera) (i : ℕ) (r : ℝ) (y : Space) :
    J.stretch i (r,y) = ![J.L y,J.X y,r,J.Y y / scale i] := by
  rw [div_eq_inv_mul]
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Camera.view (J : Camera) (i : ℕ) : J.stretch i (1,0) = eye := by
  rw [J.stretch_apply,map_zero,map_zero,map_zero,zero_div]
  rfl

/-- The same limit works at a finite mark and in the transverse direction.
Only the last coordinate needs an exact rescaling. -/
theorem Camera.stretch_limit (J : Camera) {u : ℕ → Space} {w : ℕ → ℝ} {k : ℕ → ℕ}
    {y : Space} {z v : ℝ} (cu : Tendsto u atTop (𝓝 y)) (cw : Tendsto w atTop (𝓝 z))
    (eq : ∀ᶠ i in atTop, w i * J.Y (u i) = scale (k i) * v) :
    Tendsto (fun i => J.stretch (k i) (w i,w i • u i)) atTop
      (𝓝 ![z * J.L y,z * J.X y,z,v]) := by
  simp only [J.stretch_apply,map_smul,smul_eq_mul]
  apply tendsto_pi_nhds.mpr
  have spatial (f : Space →L[ℝ] ℝ) : Tendsto (fun i => w i * f (u i)) atTop (𝓝 (z * f y)) :=
    cw.mul ((f.continuous.tendsto _).comp cu)
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  refine ⟨spatial J.L,spatial J.X,cw,(tendsto_const_nhds (x := v)).congr' ?_⟩
  filter_upwards [eq] with i hi
  exact ((div_eq_iff (scale_pos (k i)).ne').mpr (hi.trans (mul_comm ..))).symm

structure AtPlane (J : Camera) (K : Knot) (p t x z : ℝ) : Prop where
  height : 0 < z
  denom : z * J.L (ray K p t) = 1
  horiz : z * J.X (ray K p t) = x
  level : signal J K p t = 0

variable {J : Camera} {K : Knot} {p t x z v : ℝ}

theorem AtPlane.limit (h : AtPlane J K p t x z) {u : ℕ → ℝ} {k : ℕ → ℕ}
    (cu : Tendsto u atTop (𝓝 t))
    (eq : ∀ᶠ i in atTop, signal J K p (u i) = scale (k i) * (z⁻¹ * v)) :
    Tendsto (fun i => J.stretch (k i) (z,z • ray K p (u i))) atTop (𝓝 (mark x z v)) := by
  have cr : Continuous (ray K p) := K.continuous.sub continuous_const
  unfold mark
  rw [← h.denom,← h.horiz]
  apply J.stretch_limit ((cr.tendsto t).comp cu) tendsto_const_nhds
  filter_upwards [eq] with i hi
  change z * signal J K p (u i) = _
  rw [hi,mul_left_comm,mul_inv_cancel_left₀ h.height.ne']

theorem AtPlane.reach (h : AtPlane J K p t x z) (can : Can (signal J K p) t v) :
    Reach K p J.stretch t (mark x z v) := by
  have cr : Continuous (ray K p) := K.continuous.sub continuous_const
  obtain ⟨u,cu,eq⟩ := (can.mul_pos (inv_pos.mpr h.height)).approach h.level
    (J.Y.continuous.comp cr) scale_small scale_pos
  exact ⟨u,fun _ => z,cu,fun _ => h.height,h.limit (k := id) cu eq⟩

theorem reach_off (pos : 0 < signal J K p t) : Reach K p J.stretch t off := by
  change 0 < J.Y (ray K p t) at pos
  let w (i : ℕ) := scale i / J.Y (ray K p t)
  have small : Tendsto w atTop (𝓝 0) := by
    simpa [w] using scale_small.div_const (J.Y (ray K p t))
  refine ⟨fun _ => t,w,tendsto_const_nhds,fun i => div_pos (scale_pos i) pos,?_⟩
  have eq (i : ℕ) : w i * J.Y (ray K p t) = scale i * 1 := by
    rw [mul_one,div_mul_cancel₀ _ pos.ne']
  simpa only [zero_mul,off,id_eq] using J.stretch_limit (k := id)
    (tendsto_const_nhds (x := ray K p t)) small (Eventually.of_forall eq)

end
end Tame.Placed
end

/-! ## Intrexagon.Transverse -/
section

/-!
# Transverse placements on a continuous knot

The two theorems here start after the horizontal placement. The original
four marks lie in the plane through the viewer, and each chosen departure
satisfies a one-sided frequent-occurrence condition. The extra mark is
a point of the knot strictly to one side of that plane.
-/
namespace Tame.Placed
open Filter Topology Matrix Minor
noncomputable section

structure Placement (J : Camera) (K : Knot) (A B C D p : ℝ) : Prop where
  ab : A < B
  bc : B < C
  cd : C < D
  dp : D < p
  pa : p < A+1
  marks : ∃ θ ρ a b c d, Setup θ ρ a b c d ∧ AtPlane J K p A ρ a ∧ AtPlane J K p B θ b ∧
    AtPlane J K p C 1 c ∧ AtPlane J K p D 0 d

variable {J : Camera} {K : Knot} {A B C D p x : ℝ}

theorem Placement.first (p₀ : Placement J K A B C D p)
    (available : Available₁ (signal J K p) A B C D)
    (bx : B < x) (xc : x < C) (pos : 0 < signal J K p x) :
    Minor.HasCertificate K := by
  obtain ⟨θ,ρ,a,b,c,d,h,a₀,b₀,c₀,d₀⟩ := p₀.marks
  obtain ⟨α,β,γ,ν,⟨ma,mb,mc,md⟩,test⟩ := available.choose h
  exact Reach.inscribed p₀.ab bx xc p₀.cd p₀.dp p₀.pa
    (a₀.reach ma) (b₀.reach mb) (reach_off pos) (c₀.reach mc) (d₀.reach md)
    J.view (test.test h)

theorem Placement.second (p₀ : Placement J K A B C D p)
    (available : Available₂ (signal J K p) A B C D)
    (ax : A < x) (xb : x < B) (pos : 0 < signal J K p x) :
    Minor.HasCertificate K := by
  obtain ⟨θ,ρ,a,b,c,d,h,a₀,b₀,c₀,d₀⟩ := p₀.marks
  obtain ⟨α,β,γ,ν,⟨ma,mb,mc,md⟩,test⟩ := available.choose h
  exact Reach.inscribed ax xb p₀.bc p₀.cd p₀.dp p₀.pa
    (a₀.reach ma) (reach_off pos) (b₀.reach mb) (c₀.reach mc) (d₀.reach md)
    J.view (test.test h)

end
end Tame.Placed
end

/-! ## Intrexagon.Retarget -/
section

/-!
# Moving the viewer and recentering the chart

All chart operations are applied to the original knot. The allowed sets
are sets of source parameters. The transverse linear form stays unchanged.
-/
namespace Tame.Horizontal
open Placed Filter Topology Set
noncomputable section

def sites (J : Camera) (K : Knot) (p : ℝ) (S : Set ℝ) : Set Pt :=
  {a | ∃ u ∈ S, AtPlane J K p u a.1 a.2}

def tilt (J : Camera) (K : Knot) (p q : ℝ) : Pt :=
  (-J.X (ray K p q),J.L (ray K p q))

def viewers (J : Camera) (K : Knot) (p : ℝ) (S : Set ℝ) : Set Pt :=
  {t | ∃ q ∈ S, signal J K p q = 0 ∧ tilt J K p q = t}

def retarget (J : Camera) (t c d : Pt) : Camera :=
  ⟨J.L,(turn t c-turn t d)⁻¹ • (J.X - turn t d • J.L),J.Y⟩

variable {J : Camera} {K : Knot} {p q u x : ℝ} {t a b c d : Pt} {U A B C D : Set ℝ}

theorem base_mem (J : Camera) (K : Knot) (mem : p ∈ U) : (0,0) ∈ viewers J K p U :=
  ⟨p,mem,by simp [signal,ray],by simp [tilt,ray]⟩

theorem change_origin (K : Knot) (p q u : ℝ) :
    ray K q u = ray K p u - ray K p q := by
  unfold ray; abel

theorem same_signal (ht : signal J K p q = 0) (t c d : Pt) :
    signal (retarget J t c d) K q = signal J K p := by
  funext y
  change J.Y (ray K q y) = J.Y (ray K p y)
  rw [change_origin K p,map_sub,show J.Y (ray K p q) = 0 from ht,sub_zero]

theorem change_mark (ht : signal J K p q = 0) (eq : tilt J K p q = t)
    (on : AtPlane J K p u a.1 a.2) (live : 0 < den t a) (c d : Pt) :
    AtPlane (retarget J t c d) K q u (relative t c d a) (height t a) := by
  have e₁ : t.1 = -J.X (ray K p q) := (congrArg Prod.fst eq).symm
  have e₂ : t.2 = J.L (ray K p q) := (congrArg Prod.snd eq).symm
  have l : height t a * J.L (ray K q u) = 1 := by
    rw [change_origin K p,map_sub,← e₂]
    unfold height
    rw [div_mul_eq_mul_div,div_eq_iff live.ne']
    unfold den
    linarith only [on.denom]
  have h : height t a * J.X (ray K q u) = turn t a := by
    rw [change_origin K p,map_sub,sub_eq_add_neg,← e₁]
    unfold height turn num
    rw [div_mul_eq_mul_div,mul_add,on.horiz,mul_comm a.2]
  refine ⟨div_pos on.height live,l,?_,?_⟩
  · simp [retarget]
    unfold relative
    rw [mul_left_comm,mul_sub,h,mul_left_comm (height t a),l,mul_one,div_eq_inv_mul]
  · rw [same_signal ht]
    exact on.level

def Achieved (J : Camera) (K : Knot) (p : ℝ) (U A B C D : Set ℝ) : Prop :=
  ∃ (J' : Camera) (q : ℝ), q ∈ U ∧ signal J' K q = signal J K p ∧
  ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, ∃ l ∈ D,
  ∃ θ ρ w x y z, Setup θ ρ w x y z ∧ AtPlane J' K q i ρ w ∧ AtPlane J' K q j θ x ∧
    AtPlane J' K q k 1 y ∧ AtPlane J' K q l 0 z

theorem Solved.achieved (h : Solved (viewers J K p U)
    (sites J K p A) (sites J K p B) (sites J K p C) (sites J K p D)) :
    Achieved J K p U A B C D := by
  obtain ⟨t,⟨q,qu,qt,eq⟩,a,⟨i,ia,ai⟩,b,⟨j,jb,bj⟩,c,⟨k,kc,ck⟩,d,⟨l,ld,dl⟩,ok⟩ := h
  obtain ⟨db,ba,ac⟩ := ok.toOrder.chain
  have dc := sub_pos.mpr ((db.trans ba).trans ac)
  refine ⟨retarget J t c d,q,qu,same_signal qt t c d,i,ia,j,jb,k,kc,l,ld,
    _,_,_,_,_,_,ok.setup,change_mark qt eq ai ok.pa c d,change_mark qt eq bj ok.pb c d,?_,?_⟩
  · simpa [relative,div_self dc.ne'] using change_mark qt eq ck ok.pc c d
  · simpa [relative] using change_mark qt eq dl ok.pd c d

def Cyclic (A B C D U : Set ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, ∀ l ∈ D, ∀ q ∈ U, i < j ∧ j < k ∧ k < l ∧ l < q ∧ q < i+1

def Between (B C : Set ℝ) (x : ℝ) := ∀ j ∈ B, ∀ k ∈ C, j < x ∧ x < k

theorem Achieved.first (h : Achieved J K p U A B C D) (ord : Cyclic A B C D U)
    (atX : Between B C x) (pos : 0 < signal J K p x)
    (av : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, ∀ l ∈ D, Available₁ (signal J K p) i j k l) :
    Minor.HasCertificate K := by
  obtain ⟨J',q,qu,eq,i,ia,j,jb,k,kc,l,ld,good⟩ := h
  obtain ⟨ij,jk,kl,lq,qi⟩ := ord i ia j jb k kc l ld q qu
  have pl : Placement J' K i j k l q := ⟨ij,jk,kl,lq,qi,good⟩
  exact pl.first (by rw [eq]; exact av i ia j jb k kc l ld)
    (atX j jb k kc).1 (atX j jb k kc).2 (by rwa [eq])

theorem Achieved.second (h : Achieved J K p U A B C D) (ord : Cyclic A B C D U)
    (atX : Between A B x) (pos : 0 < signal J K p x)
    (av : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, ∀ l ∈ D, Available₂ (signal J K p) i j k l) :
    Minor.HasCertificate K := by
  obtain ⟨J',q,qu,eq,i,ia,j,jb,k,kc,l,ld,good⟩ := h
  obtain ⟨ij,jk,kl,lq,qi⟩ := ord i ia j jb k kc l ld q qu
  have pl : Placement J' K i j k l q := ⟨ij,jk,kl,lq,qi,good⟩
  exact pl.second (by rw [eq]; exact av i ia j jb k kc l ld)
    (atX i ia j jb).1 (atX i ia j jb).2 (by rwa [eq])

end
end Tame.Horizontal
end

/-! ## Intrexagon.Supports -/
section

/-!
# Countably many common support lines in the plane

Think of the map u ↦ (L u, X u). At a contact with the line
X = m L + b a mark may be restricted to any fixed subset of parameters.
The two sets of parameters may differ. Each choice of separated boxes and
senses of extremum supports at most one common line.
-/
namespace Tame.Support
open Set Filter Topology
noncomputable section

abbrev Line := ℝ × ℝ

def value (X L : ℝ → ℝ) (w : Line) (u : ℝ) := X u - w.1 * L u - w.2

def Varies (X L : ℝ → ℝ) (w : Line) (S : Set ℝ) (u : ℝ) :=
  (∃ᶠ y in 𝓝 u, y ∈ S ∧ value X L w y < 0) ∧
    (∃ᶠ y in 𝓝 u, y ∈ S ∧ 0 < value X L w y)

structure Touch (X L : ℝ → ℝ) (w : Line) (S : Set ℝ) (u : ℝ) : Prop where
  mem : u ∈ S
  eq : value X L w u = 0
  fixed : ¬ Varies X L w S u

def exceptional (X L : ℝ → ℝ) (S T : Set ℝ) : Set Line :=
  {w | ∃ u v, L u < L v ∧ Touch X L w S u ∧ Touch X L w T v}

abbrev Code := ℚ × ℚ × Bool
def window (S : Set ℝ) (k : Code) := S ∩ Ioo (k.1:ℝ) (k.2.1:ℝ)

def oneSide (r : Bool) (x : ℝ) : Prop := if r then 0 ≤ x else x ≤ 0

def Contact (X L : ℝ → ℝ) (w : Line) (S : Set ℝ) (k : Code) :=
  (∃ u ∈ window S k, value X L w u = 0) ∧
  ∀ i ∈ window S k, oneSide k.2.2 (value X L w i)

variable {X L : ℝ → ℝ} {w z : Line} {u v : ℝ} {S T : Set ℝ} {k l : Code}

private theorem bounds (h : Contact X L w S k) (g : Contact X L z S k) :
    ∃ i ∈ window S k, w.1 * L i + w.2 ≤ z.1 * L i + z.2 := by
  obtain ⟨⟨a,ak,aw⟩,s⟩ := h
  obtain ⟨⟨b,bk,bz⟩,t⟩ := g
  cases eq : k.2.2
  · have d := t a ak
    simp only [oneSide,eq,Bool.false_eq_true,↓reduceIte,value] at d
    unfold value at aw
    exact ⟨a,ak,by linarith only [aw,d]⟩
  · have d := s b bk
    simp only [oneSide,eq,↓reduceIte,value] at d
    unfold value at bz
    exact ⟨b,bk,by linarith only [bz,d]⟩

private theorem slope (sep : ∀ u ∈ window S k, ∀ v ∈ window T l, L u < L v)
    (a : Contact X L w S k) (b : Contact X L w T l)
    (c : Contact X L z S k) (d : Contact X L z T l) : w.1 ≤ z.1 := by
  obtain ⟨i,ik,lo⟩ := bounds c a
  obtain ⟨j,jl,hi⟩ := bounds b d
  by_contra! big
  linarith only [lo,hi,mul_pos (sub_pos.mpr big) (sub_pos.mpr (sep i ik j jl))]

private theorem supports_unique_contact :
    {w | (∀ u ∈ window S k, ∀ v ∈ window T l, L u < L v) ∧
      Contact X L w S k ∧ Contact X L w T l}.Subsingleton := by
  rintro w ⟨sep,a,b⟩ z ⟨_,c,d⟩
  have h := (slope sep a b c d).antisymm (slope sep c d a b)
  obtain ⟨i,_,ij⟩ := bounds a c
  obtain ⟨j,_,ji⟩ := bounds c a
  rw [h] at ij ji
  exact Prod.ext h (by linarith only [ij,ji])

private theorem Touch.code (h : Touch X L w S u) {W : Set ℝ} (hw : W ∈ 𝓝 u) :
    ∃ k, window S k ⊆ W ∧ Contact X L w S k := by
  have choice : ∃ r : Bool, ∀ᶠ y in 𝓝 u, y ∈ S → oneSide r (value X L w y) := by
    have bad := h.fixed
    unfold Varies at bad
    rcases not_and_or.mp bad with n|n
    · refine ⟨true,?_⟩
      filter_upwards [not_frequently.mp n] with y ny my
      exact le_of_not_gt fun lt => ny ⟨my,lt⟩
    · refine ⟨false,?_⟩
      filter_upwards [not_frequently.mp n] with y ny my
      exact le_of_not_gt fun lt => ny ⟨my,lt⟩
  obtain ⟨r,e⟩ := choice
  obtain ⟨a,b,⟨lo,hi⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hw e)
  obtain ⟨i,ai,iu⟩ := exists_rat_btwn lo
  obtain ⟨j,uj,jb⟩ := exists_rat_btwn hi
  refine ⟨(i,j,r),fun y hy => ?_,⟨u,⟨h.mem,iu,uj⟩,h.eq⟩,fun y hy => ?_⟩
  · exact (inc (show y ∈ Ioo a b from ⟨ai.trans hy.2.1,hy.2.2.trans jb⟩)).1
  · exact (inc (show y ∈ Ioo a b from ⟨ai.trans hy.2.1,hy.2.2.trans jb⟩)).2 hy.1

theorem exceptional_countable (X : ℝ → ℝ) (cL : Continuous L) (S T : Set ℝ) :
    (exceptional X L S T).Countable := by
  let R (k l : Code) := {w | (∀ u ∈ window S k, ∀ v ∈ window T l, L u < L v) ∧
    Contact X L w S k ∧ Contact X L w T l}
  have small : (⋃ k, ⋃ l, R k l).Countable :=
    countable_iUnion fun k => countable_iUnion fun l => supports_unique_contact.countable
  apply small.mono
  rintro w ⟨u,v,lt,h,g⟩
  obtain ⟨m,lo,hi⟩ := exists_between lt
  obtain ⟨k,ks,kc⟩ := h.code ((cL.tendsto _).eventually (gt_mem_nhds lo))
  obtain ⟨l,ls,lc⟩ := g.code ((cL.tendsto _).eventually (lt_mem_nhds hi))
  apply mem_iUnion₂.mpr
  exact ⟨k,l,fun i ik j jl => lt_trans (ks ik) (ls jl),kc,lc⟩

end
end Tame.Support
end

/-! ## Tame.SmallFibers -/
section

/-!
# Zero-dimensional sets of frame parameters

A connected subset maps into one point of a totally disconnected image.
Once its fiber is totally disconnected as well, the subset is a singleton
if nonempty. On compact Hausdorff spaces this gives the finite clopen
partitions used to choose levels in Section 5.

The countable cover step for the exceptional bases follows by applying
the connected-cover lemma to closures of connected subsets.
-/
namespace Tame.Continuation
open Set

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The fiber argument also works on a restricted piece of the frame space. -/
theorem isTotallyDisconnected_of_image_fibers {S : Set X} {f : X → Y}
    (hf : ContinuousOn f S) (himage : IsTotallyDisconnected (f '' S))
    (hfib : ∀ y ∈ f '' S, IsTotallyDisconnected (S ∩ f ⁻¹' {y})) :
    IsTotallyDisconnected S := by
  intro T hTS hT x hx z hz
  have hpoint := himage (f '' T) (image_mono hTS) (hT.image f (hf.mono hTS))
  have hsub : T ⊆ S ∩ f ⁻¹' {f x} := fun t ht =>
    ⟨hTS ht, hpoint (mem_image_of_mem f ht) (mem_image_of_mem f hx)⟩
  exact hfib (f x) (mem_image_of_mem f (hTS hx)) T hsub hT hx hz

end Tame.Continuation
end

/-! ## ConeTags -/
section

/-! One collection of weights interpolates both the times and the fields.
Near the compact set exactly the prescribed label has weight one. -/

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology
noncomputable section

variable {E : Type*} [TopologicalSpace E] [T2Space E] [NormalSpace E] {X : Set E}

/-- Separate one fiber from its complement by a cutoff that is constant
on a neighborhood of each part. -/
private theorem tag_cutoff (cx : IsCompact X) {ι : Type*}
    (tag : X → ι) (lc : IsLocallyConstant tag) (a : ι) :
    ∃ f : C(E, ℝ), (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x : X, tag x = a → ∀ᶠ y in 𝓝 x.val, f y = 1) ∧
      (∀ x : X, tag x ≠ a → ∀ᶠ y in 𝓝 x.val, f y = 0) := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp cx
  let A := {x : X | tag x = a}
  have c : IsClopen A := lc.isClopen_fiber a
  have ca := (c.isClosed.isCompact.image continuous_subtype_val).isClosed
  have cb := (c.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have disj : Disjoint (Subtype.val '' A) (Subtype.val '' Aᶜ) :=
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨U,⟨u,uc⟩,V,⟨v,vc⟩,uv⟩ := (disjoint_nhdsSet_nhdsSet ca cb disj).exists_mem_filter_basis
    (closed_nhdsSet_basis _ ca) (closed_nhdsSet_basis _ cb)
  obtain ⟨f, fv, fu, fr⟩ := exists_continuous_zero_one_of_isClosed vc uc uv.symm
  refine ⟨f,fr,fun x hx => ?_,fun x hx => ?_⟩
  · exact Filter.mem_of_superset
      (mem_nhdsSet_iff_forall.mp u _ (mem_image_of_mem _ (show x ∈ A from hx))) fu
  exact Filter.mem_of_superset
    (mem_nhdsSet_iff_forall.mp v _ (mem_image_of_mem _ (show x ∈ Aᶜ from hx))) fv

/-- Extend the indicator weights of finitely many labels. At each step
multiply the earlier weights by the complement of the new cutoff. -/
theorem tag_weights (cx : IsCompact X) {ι : Type*} [DecidableEq ι]
    (tag : X → ι) (lc : IsLocallyConstant tag) (a₀ : ι) :
    ∃ (s : Finset ι) (g : ι → E → ℝ), (∀ x, tag x ∈ s) ∧
      (∀ a, Continuous (g a)) ∧ (∀ y a, 0 ≤ g a y) ∧ (∀ y, ∑ a ∈ s, g a y = 1) ∧
      ∀ x : X, ∀ᶠ y in 𝓝 x.val, ∀ a, g a y = if a = tag x then 1 else 0 := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp cx
  let s := insert a₀ lc.range_finite.toFinset
  have mem (x) : tag x ∈ s := Finset.mem_insert_of_mem (by simp)
  have build (r : Finset ι) (sub : r ⊆ s) :
      ∃ g : ι → E → ℝ, (∀ a, Continuous (g a)) ∧ (∀ y a, 0 ≤ g a y) ∧
        (∀ y, ∑ a ∈ s, g a y = 1) ∧
        ∀ x : X, tag x ∈ r → ∀ᶠ y in 𝓝 x.val, ∀ a, g a y = if a = tag x then 1 else 0 := by
    induction r using Finset.induction_on with
    | empty =>
      exact ⟨fun a _ => if a = a₀ then 1 else 0, fun _ => continuous_const,
        fun _ a => by by_cases eq : a = a₀ <;> simp [eq],fun _ => by simp [s],by simp⟩
    | @insert b r hb ih =>
      obtain ⟨bs,rs⟩ := Finset.insert_subset_iff.mp sub
      obtain ⟨g,c,p,u,n⟩ := ih rs
      obtain ⟨f,h,h₁,h₀⟩ := tag_cutoff cx tag lc b
      refine ⟨fun a y => (if a = b then f y else 0) + (1 - f y) * g a y,?_,?_,?_,?_⟩
      · intro a
        by_cases eq : a = b <;> simp [eq] <;> fun_prop
      · intro y a
        exact add_nonneg (by split; exact (h y).1; exact le_rfl)
          (mul_nonneg (sub_nonneg.mpr (h y).2) (p y a))
      · intro y
        rw [Finset.sum_add_distrib,← Finset.mul_sum,u]
        simp [bs]
      intro x hx
      rcases Finset.mem_insert.mp hx with eq|hx
      · filter_upwards [h₁ x eq] with y hy a
        simp [hy,eq]
      filter_upwards [h₀ x (fun e => hb (e ▸ hx)),n x hx] with y hy z a
      simp [hy,z]
  obtain ⟨g,c,p,u,n⟩ := build s (Finset.Subset.refl _)
  exact ⟨s,g,mem,c,p,u,fun x => n x (mem x)⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## FamilyAvoid -/
section

/-!
# Dense graph conditions over totally disconnected compact sets

Select a small additive correction on each part of a finite clopen
partition of the constrained base. Convex interpolation extends the
correction to the entire base with the same strict norm bound.
The target space may itself be a space of continuous paths.
-/
namespace Tame
open Set Topology Metric
noncomputable section
variable {B E : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set B}

omit [NormedSpace ℝ E] in
theorem open_family (hc : IsCompact S) {P : Set (B × E)} (op : IsOpen P) :
    IsOpen {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} := by
  have cont : Continuous (fun g : C(B,E) => (ContinuousMap.id B).prodMk g) :=
    ContinuousMap.continuous_prodMk.comp (continuous_const.prodMk continuous_id)
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hc op).preimage cont

theorem open_dense_family (hc : IsCompact S) (hd : IsTotallyDisconnected S)
    {P : Set (B × E)} (op : IsOpen P) (dense : ∀ x ∈ S, Dense {e : E | (x,e) ∈ P}) :
    IsOpen {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} ∧
      Dense {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} := by
  refine ⟨open_family hc op, Metric.dense_iff.mpr ?_⟩
  intro f r hr
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  letI : TotallyDisconnectedSpace S := totallyDisconnectedSpace_subtype_iff.mpr hd
  let U (d : ball (0:E) r) := {x : S | (x.val,f x + d.val) ∈ P}
  have opened (d) : IsOpen (U d) := op.preimage
    (continuous_subtype_val.prodMk ((f.continuous.comp continuous_subtype_val).add continuous_const))
  have cover (x : S) : ∃ d, x ∈ U d := by
    obtain ⟨e,b,good⟩ := Metric.dense_iff.mp (dense x x.property) (f x) r hr
    have small : e - f x ∈ ball (0:E) r := by
      simpa [Metric.mem_ball,dist_eq_norm] using b
    refine ⟨⟨e-f x,small⟩,?_⟩
    change (x.val,f x + (e-f x)) ∈ P
    rwa [add_sub_cancel]
  classical
  obtain ⟨tag,lc,hit⟩ := Continuation.clopen_choice (U := U) (by
    intro x
    obtain ⟨d,mem⟩ := cover x
    exact ⟨d,exists_isClopen_mem_of_isOpen (opened d) mem⟩)
  obtain ⟨s,w,mem,c,p,u,n⟩ := Ray.Box.ConeTest.tag_weights hc tag lc ⟨0,mem_ball_self hr⟩
  let h : C(B,E) := ⟨fun x => ∑ i ∈ s, w i x • i.val,
    continuous_finsetSum _ fun i _ => (c i).smul continuous_const⟩
  refine ⟨f+h,Metric.mem_ball.mpr ((ContinuousMap.dist_lt_iff hr).mpr ?_),?_⟩
  · intro x
    have b : h x ∈ ball (0:E) r := (convex_ball 0 r).sum_mem
      (w := fun i => w i x) (z := fun i => i.val) (fun i _ => p x i) (u x) (fun i _ => i.property)
    simpa [dist_eq_norm,Metric.mem_ball] using b
  intro x hx
  let y : S := ⟨x,hx⟩
  have eq : h x = (tag y).val := by
    change ∑ i ∈ s, w i y.val • i.val = _
    simp [(n y).self_of_nhds,ite_smul,mem]
  change (x,f x + h x) ∈ P
  rw [eq]
  exact hit y

theorem dense_families [CompleteSpace E] {ι : Type*} [Countable ι]
    (S : ι → Set B) (P : ι → Set (B × E)) (hc : ∀ i, IsCompact (S i))
    (hd : ∀ i, IsTotallyDisconnected (S i)) (op : ∀ i, IsOpen (P i))
    (dense : ∀ i, ∀ x ∈ S i, Dense {e : E | (x,e) ∈ P i}) :
    Dense {g : C(B,E) | ∀ i, ∀ x ∈ S i, (x,g x) ∈ P i} := by
  have h := fun i => open_dense_family (hc i) (hd i) (op i) (dense i)
  rw [ofPred_forall]
  exact dense_iInter_of_isOpen (fun i => (h i).1) (fun i => (h i).2)

end
end Tame
end

/-! ## Tame.AvoidLevels -/
section

/-! Scalar level avoidance is the graph condition that the product
of the observed growth and the chosen weight must miss the level. -/
namespace Tame
open Set
noncomputable section

/-- A single continuous multiplier avoids each prescribed positive level
on its own compact totally disconnected subset of the base. -/
theorem avoid_levels {B ι : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [Countable ι] (g : B → ℝ) (hg : Continuous g) {L : ι → ℝ}
    (hL : ∀ i, 0 < L i) (S : ι → Set B)
    (hc : ∀ i, IsCompact (S i)) (hd : ∀ i, IsTotallyDisconnected (S i)) :
    ∃ f : C(B, ℝ), (∀ x, f x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ i x, x ∈ S i → g x * f x ≠ L i := by
  let P (i) := {z : B × ℝ | g z.1 * z.2 ≠ L i}
  have op (i) : IsOpen (P i) :=
    (isClosed_eq ((hg.comp continuous_fst).mul continuous_snd)
      (continuous_const (y := L i))).isOpen_compl
  have den (i x) (_ : x ∈ S i) : Dense {e : ℝ | (x,e) ∈ P i} := by
    apply (dense_compl_singleton (L i / g x)).mono
    intro e ne eq
    have nz : g x ≠ 0 := left_ne_zero_of_mul ((show g x * e = L i from eq).symm ▸ (hL i).ne')
    exact ne ((eq_div_iff nz).mpr ((mul_comm e _).trans eq))
  have dense := dense_families S P hc hd op den
  obtain ⟨f,near,avoids⟩ := Metric.dense_iff.mp dense (ContinuousMap.const B 1)
    (1/4) (by norm_num)
  refine ⟨f,fun x => ?_,avoids⟩
  have h : dist (f x) (1:ℝ) < 1/4 :=
    (ContinuousMap.dist_lt_iff (f := f) (g := ContinuousMap.const B 1)
      (by norm_num : (0:ℝ) < 1/4)).mp near x
  rw [Real.dist_eq,abs_lt] at h
  constructor <;> linarith

end
end Tame
end

/-! ## Tame.LineList -/
section

/-!
# Excluding lines that carry straight subarcs

Two rational parameter times inside a nontrivial straight subarc
determine its supporting line. Thus one countable list suffices for all
such lines and any additional countably many prescribed lines.
-/
namespace Tame.Ray.Box
open Set
noncomputable section
variable (K : Knot) {τ w L : ℝ}

/-- Two distinct points of a line determine that same spatial line. -/
theorem chord_line {A V X Y : Space}
    (hx : X ∈ axisLine A V) (hy : Y ∈ axisLine A V) (ne : X ≠ Y) :
    axisLine X (Y-X) = axisLine A V := by
  let M := Submodule.span ℝ {V}
  change X - A ∈ M at hx
  change Y - A ∈ M at hy
  have diff : Y-X ∈ M := by
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem hy hx
  obtain ⟨r,er⟩ := Submodule.mem_span_singleton.mp diff
  have rn : r ≠ 0 := by
    intro z
    rw [z,zero_smul] at er
    exact (sub_ne_zero.mpr ne.symm) er.symm
  ext Z
  change Z-X ∈ Submodule.span ℝ {Y-X} ↔ Z-A ∈ M
  rw [← er,Submodule.span_singleton_smul_eq rn.isUnit]
  constructor
  · intro h
    simpa only [sub_add_sub_cancel] using M.add_mem h hx
  · intro h
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem h hx

/-- A constant reading at two distinct points of a line is constant
on the entire line, including both additional hits. -/
theorem height_on_line {A V U W : Space} (u : U ∈ axisLine A V)
    (w : W ∈ axisLine A V) (ne : U ≠ W) (H : Space →ₗ[ℝ] ℝ)
    (eq : H W = H U) {Y} (on : Y ∈ axisLine A V) : H Y = H U := by
  rw [← chord_line u w ne] at on
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp on
  apply sub_eq_zero.mp
  rw [← map_sub,← hr,map_smul,map_sub,eq,sub_self,smul_zero]

def rationalLines : Set (Set Space) :=
  range fun p : ℚ × ℚ => axisLine (K.curve p.1) (K.curve p.2 - K.curve p.1)

theorem rational_of_arc (l : LineParam) {a b : ℝ} (lt : a < b)
    (arc : ∀ t ∈ Icc a b, K.curve t ∈ through K l) :
    through K l ∈ rationalLines K := by
  obtain ⟨q,aq,qb⟩ := exists_rat_btwn lt
  obtain ⟨r,qr,up⟩ := exists_rat_btwn (lt_min qb (lt_add_of_pos_right (q:ℝ) zero_lt_one))
  obtain ⟨rb,small⟩ := lt_min_iff.mp up
  exact ⟨(q,r),chord_line (A := K.curve l.1) (V := l.2) (arc q ⟨aq.le,qb.le⟩)
    (arc r ⟨(aq.trans qr).le,rb.le⟩) (knot_distinct K qr small)⟩

end
end Tame.Ray.Box
end

/-! ## Intrexagon.TraceSet -/
section

/-!
# The closed set on which the direction changes

A locally constant direction on the complement of this set can be
continued until the set is reached, from either side. No hypothesis
of bounded variation is involved.
-/

namespace Tame.View
open Set Filter Topology Ray Ray.Box
noncomputable section

def changes (K : Knot) (t : ℝ) : Set ℝ :=
  {x | ∀ U ∈ 𝓝 x, Turns K t U}

def onRay (K : Knot) (t : ℝ) (n : Space) : Set ℝ :=
  K.curve ⁻¹' axisLine (K.curve t) n

variable {K : Knot} {t x y : ℝ} {n : Space} {I J : Set ℝ}

theorem onRay_closed (K : Knot) (t : ℝ) (n : Space) :
    IsClosed (onRay K t n) :=
  (axisLine_closed _ _).preimage K.continuous

theorem on_self (K : Knot) (t x : ℝ) : x ∈ onRay K t (ray K t x) :=
  show ray K t x ∈ Submodule.span ℝ {ray K t x} from
    Submodule.subset_span (mem_singleton _)

theorem onRay_unique (hx : x ∈ Ioo t (t+1)) (mem : x ∈ onRay K t n) :
    onRay K t (ray K t x) = onRay K t n := by
  have same : axisLine (K.curve t) (K.curve x - K.curve t) = axisLine (K.curve t) n :=
    chord_line (by simp [axisLine]) mem (knot_distinct K hx.1 hx.2)
  exact congrArg (fun v => K.curve ⁻¹' v) same

theorem stops (h : x ∉ changes K t) : ∃ n, x ∈ interior (onRay K t n) := by
  unfold changes at h
  simp only [mem_ofPred_eq, Turns] at h
  push Not at h
  obtain ⟨U,hU,n,s⟩ := h
  exact ⟨n,mem_interior_iff_mem_nhds.mpr (mem_of_superset hU (fun u hu => s u hu))⟩

/-- A whole connected interval on which a given line has no changing hit
lies on that line as soon as it has any hit. -/
theorem same_ray (conn : IsPreconnected I) (sub : I ⊆ Ioo t (t+1))
    (hx : x ∈ I) (hit : x ∈ onRay K t n)
    (avoid : ∀ q ∈ I, q ∈ onRay K t n → q ∉ changes K t) : I ⊆ onRay K t n := by
  have inside (q : ℝ) (hq : q ∈ I) (onq : q ∈ onRay K t n) :
      q ∈ interior (onRay K t n) := by
    obtain ⟨v,hv⟩ := stops (avoid q hq onq)
    rw [← onRay_unique (sub hq) onq, onRay_unique (sub hq) (interior_subset hv)]
    exact hv
  have cl := closure_minimal (interior_subset : interior (onRay K t n) ⊆ _)
    (onRay_closed K t n)
  exact (conn.subset_of_closure_inter_subset isOpen_interior
    ⟨x,hx,inside x hx hit⟩ (fun q hq => inside q hq.2 (cl hq.1))).trans interior_subset

theorem Window.changing_point (w : Window K t I) : (I ∩ changes K t).Nonempty := by
  obtain ⟨x,hx⟩ := w.nonempty
  by_contra no
  have s := same_ray w.conn w.sub hx (on_self K t x)
    (fun q hq _ m => no ⟨q,hq,m⟩)
  obtain ⟨u,hu,miss⟩ := w.turn (ray K t x)
  exact miss (s hu)

/-- The entire set of directions on a window is seen on the changing set. -/
theorem Window.capture (w : Window K t I) (hx : x ∈ I) :
    ∃ y ∈ I ∩ changes K t, y ∈ onRay K t (ray K t x) := by
  by_contra! no
  have s := same_ray w.conn w.sub hx (on_self K t x)
    (fun q hq m v => no q ⟨hq,v⟩ m)
  obtain ⟨u,hu,miss⟩ := w.turn (ray K t x)
  exact miss (s hu)

theorem Window.turn_changes (w : Window K t I) : Turns K t (I ∩ changes K t) := by
  intro n
  obtain ⟨x,hx,miss⟩ := w.turn n
  obtain ⟨y,hy,h⟩ := w.capture hx
  refine ⟨y,hy,?_⟩
  intro hit
  apply miss
  change x ∈ onRay K t n
  rw [← onRay_unique (w.sub hy.1) (show y ∈ onRay K t n from hit),
    onRay_unique (w.sub hy.1) h]
  exact on_self K t x

/-- A line missing the base point cannot contain all changing marks
in a window unless the window has a straight subinterval on that line. -/
theorem Window.line_interval (w : Window K t I) {A v : Space}
    (along : ∀ u ∈ I ∩ changes K t, K.curve u ∈ axisLine A v) :
    K.curve t ∉ axisLine A v ∧
      ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ I ∧ ∀ u ∈ Ioo a b, K.curve u ∈ axisLine A v := by
  obtain ⟨x,hx⟩ := w.changing_point
  have ne : K.curve t ∉ axisLine A v := by
    intro incl
    have same := chord_line incl (along x hx)
      (knot_distinct K (w.sub hx.1).1 (w.sub hx.1).2)
    obtain ⟨z,hz,miss⟩ := w.turn_changes (K.curve x - K.curve t)
    rw [same] at miss
    exact miss (along z hz)
  obtain ⟨y,hy,miss⟩ := w.turn_changes (ray K t x)
  have diff : x ≠ y := by rintro rfl; exact miss (on_self K t x)
  suffices step : ∀ a ∈ I ∩ changes K t, ∀ b ∈ I ∩ changes K t, a < b →
      ∀ u ∈ Ioo a b, K.curve u ∈ axisLine A v by
    rcases diff.lt_or_gt with xy|yx
    · exact ⟨ne,x,y,xy,Ioo_subset_Icc_self.trans (w.conn.ordConnected.out hx.1 hy.1),
        step x hx y hy xy⟩
    · exact ⟨ne,y,x,yx,Ioo_subset_Icc_self.trans (w.conn.ordConnected.out hy.1 hx.1),
        step y hy x hx yx⟩
  intro a ha b hb _ u hu
  by_contra bad
  have off : u ∉ changes K t :=
    fun h => bad (along u ⟨w.conn.ordConnected.out ha.1 hb.1 (Ioo_subset_Icc_self hu),h⟩)
  have look (J : Set ℝ) (conn : IsPreconnected J) (sub : J ⊆ I) (huJ : u ∈ J)
      (point : (J ∩ changes K t).Nonempty) :
      ∃ q ∈ J ∩ changes K t, q ∈ onRay K t (ray K t u) := by
    by_contra! no
    have s := same_ray conn (sub.trans w.sub) huJ (on_self K t u)
      (fun q hq m g => no q ⟨hq,g⟩ m)
    obtain ⟨q,hq⟩ := point
    exact no q hq (s hq.1)
  have left : Icc a u ⊆ I :=
    w.conn.ordConnected.out ha.1 (w.conn.ordConnected.out ha.1 hb.1 (Ioo_subset_Icc_self hu))
  have right : Icc u b ⊆ I :=
    w.conn.ordConnected.out (left (right_mem_Icc.mpr hu.1.le)) hb.1
  obtain ⟨c,⟨hc,gc⟩,rc⟩ := look _ isPreconnected_Icc left (right_mem_Icc.mpr hu.1.le)
    ⟨a,left_mem_Icc.mpr hu.1.le,ha.2⟩
  obtain ⟨d,⟨hd,gd⟩,rd⟩ := look _ isPreconnected_Icc right (left_mem_Icc.mpr hu.2.le)
    ⟨b,right_mem_Icc.mpr hu.2.le,hb.2⟩
  have cd : c ≠ d := by
    intro he
    have h : c = u := le_antisymm hc.2 (he.symm ▸ hd.1)
    exact off (h ▸ gc)
  have knotne := (self_inj K t).ne (w.sub (left hc)) (w.sub (right hd)) cd
  have same := (chord_line (along c ⟨left hc,gc⟩) (along d ⟨right hd,gd⟩) knotne).symm.trans
    (chord_line (show K.curve c ∈ axisLine (K.curve t) (ray K t u) from rc) rd knotne)
  rw [same] at ne
  exact ne (by simp [axisLine])

end
end Tame.View
end

/-! ## Intrexagon.ViewSet -/
section

/-!
# Straight and nonlinear sets of viewpoints

We extract a compact set of viewpoints even when radial intervals
are dense. Both alternatives below refer to the original embedding.
-/
namespace Tame.View
open Set Filter Topology Ray
noncomputable section

def StraightViewer (K : Knot) (t : ℝ) (I : Set ℝ) : Prop :=
  ∃ (a b : ℝ) (A n : Space), a < b ∧ Ioo a b ⊆ I ∧ K.curve t ∉ axisLine A n ∧
    ∀ u ∈ Ioo a b, K.curve u ∈ axisLine A n

/-- Every nonempty relatively open part misses every prescribed line at
some point. This condition also excludes isolated parameters. -/
structure ViewSet (K : Knot) (I C : Set ℝ) : Prop where
  cp : IsCompact C
  filled : C.Nonempty
  inside : C ⊆ I
  off : ∀ U : Set ℝ, IsOpen U → (U ∩ C).Nonempty →
    ∀ A n : Space, ∃ u ∈ U ∩ C, K.curve u ∉ axisLine A n

variable {K : Knot} {t x : ℝ} {I C : Set ℝ}

/-- The reduction does not need the viewing arc itself to be planar. -/
theorem Window.viewers (w : Window K t I) :
    StraightViewer K t I ∨ ∃ C : Set ℝ, ViewSet K I C := by
  by_cases hs : StraightViewer K t I
  · exact Or.inl hs
  right
  obtain ⟨x,hx,jx⟩ := w.changing_point
  obtain ⟨a,b,_,mem,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (w.opened.mem_nhds hx)
  let J := interior (Icc a b)
  have op : IsOpen J := isOpen_interior
  have xJ : x ∈ J := mem_interior_iff_mem_nhds.mpr mem
  let C := closure (J ∩ changes K t)
  have inc : J ∩ changes K t ⊆ Icc a b := fun _ hz => interior_subset hz.1
  refine ⟨C,isCompact_Icc.closure_of_subset inc,
    ⟨x,subset_closure ⟨xJ,jx⟩⟩,(closure_minimal inc isClosed_Icc).trans sub,?_⟩
  intro U uo hit A v
  by_contra! incl
  obtain ⟨q,hq,mq⟩ := hit
  obtain ⟨y,hy,yj,yc⟩ := mem_closure_iff.mp mq U uo hq
  obtain ⟨l,r,ym,lr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((uo.inter op).mem_nhds (show y ∈ U ∩ J from ⟨hy,yj⟩))
  have li : Ioo l r ⊆ I := fun _ h => sub (interior_subset (lr h).2)
  have small : Window K t (Ioo l r) :=
    ⟨isOpen_Ioo,isPreconnected_Ioo,li.trans w.sub,yc _ (Ioo_mem_nhds ym.1 ym.2)⟩
  have along (p) (hp : p ∈ Ioo l r ∩ changes K t) : K.curve p ∈ axisLine A v :=
    incl p ⟨(lr hp.1).1,subset_closure ⟨(lr hp.1).2,hp.2⟩⟩
  obtain ⟨miss,u,z,uz,smallsub,onl⟩ := small.line_interval along
  exact hs ⟨u,z,A,v,uz,smallsub.trans li,miss,onl⟩

end
end Tame.View
end

/-! ## Intrexagon.Generic -/
section

/-!
# Generic viewers avoid all common support lines

We work in the compact viewing set itself. The only hypothesis on its
relative open sets is that their images are contained in no line.
-/
namespace Tame.Support
open Placed Filter Topology Set
noncomputable section

def Clean (X L : ℝ → ℝ) (𝒮 : Set (Set ℝ)) (p : ℝ) :=
  ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, ∀ w ∈ exceptional X L S T, value X L w p ≠ 0

def Faithful (J : Camera) := ∀ i : Space, J.L i = 0 → J.X i = 0 → J.Y i = 0 → i = 0

variable {X L : ℝ → ℝ} {𝒮 : Set (Set ℝ)} {C I S T : Set ℝ} {K : Knot} {J : Camera}
  {w : Line} {u v p : ℝ}

theorem Clean.one (h : Clean X L 𝒮 p) (s : S ∈ 𝒮) (t : T ∈ 𝒮)
    (vp : value X L w p = 0) (ne : L u ≠ L v)
    (us : u ∈ S) (vt : v ∈ T) (vu : value X L w u = 0) (vv : value X L w v = 0) :
    Varies X L w S u ∨ Varies X L w T v := by
  by_contra! bad
  have a : Touch X L w S u := ⟨us,vu,bad.1⟩
  have b : Touch X L w T v := ⟨vt,vv,bad.2⟩
  rcases ne.lt_or_gt with lt|gt
  · exact h S s T t w ⟨u,v,lt,a,b⟩ vp
  · exact h T t S s w ⟨v,u,gt,b,a⟩ vp

theorem clean_generic (cX : Continuous X) (cL : Continuous L) (f : 𝒮.Countable)
    (miss : ∀ w, Dense {p : C | value X L w p ≠ 0}) :
    ∀ᶠ p : C in residual C, Clean X L 𝒮 p := by
  unfold Clean
  refine (eventually_countable_ball f).mpr fun S _ =>
    (eventually_countable_ball f).mpr fun T _ =>
      (eventually_countable_ball (exceptional_countable X cL S T)).mpr fun z _ => ?_
  have c : Continuous (fun p : C => value X L z p) :=
    ((cX.comp continuous_subtype_val).sub
      (continuous_const.mul (cL.comp continuous_subtype_val))).sub continuous_const
  exact residual_of_dense_open (isOpen_ne_fun c continuous_const) (miss z)

theorem Faithful.direction (f : Faithful J) (m : ℝ) :
    ∃ n : Space, ∀ i : Space, J.Y i = 0 → J.X i = m * J.L i → J.L i • n = i := by
  by_cases h : ∃ u, J.Y u = 0 ∧ J.X u = m * J.L u ∧ J.L u ≠ 0
  · obtain ⟨u,y,x,nz⟩ := h
    refine ⟨(J.L u)⁻¹ • u,?_⟩
    intro i iy ix
    apply sub_eq_zero.mp
    apply f
    · simp only [map_sub,map_smul,smul_eq_mul]
      field_simp; ring
    · simp only [map_sub,map_smul,smul_eq_mul,x,ix]
      field_simp; ring
    · simp [y,iy]
  · refine ⟨0,?_⟩
    intro i y x
    have z : J.L i = 0 := by_contra fun ne => h ⟨i,y,x,ne⟩
    have eq := f i z (by rw [x,z,mul_zero]) y
    rw [eq,smul_zero]

theorem Faithful.miss (f : Faithful J) (views : View.ViewSet K I C)
    (flat : ∀ u ∈ C, J.Y (K.curve u) = J.Y (K.curve p)) (w : Line) :
    Dense {q : C | value (J.X ∘ K.curve) (J.L ∘ K.curve) w q ≠ 0} := by
  intro q
  rw [mem_closure_iff]
  intro W op mem
  obtain ⟨U,uo,rfl⟩ := isOpen_induced_iff.mp op
  by_cases hit : value (J.X ∘ K.curve) (J.L ∘ K.curve) w q = 0
  · obtain ⟨n,dn⟩ := f.direction w.1
    obtain ⟨u,⟨uu,uc⟩,off⟩ := views.off U uo ⟨q,mem,q.property⟩ (K.curve q) n
    refine ⟨⟨u,uc⟩,uu,?_⟩
    intro eq
    apply off
    apply Submodule.mem_span_singleton.mpr
    refine ⟨_,dn _ ?_ ?_⟩
    · rw [map_sub,flat _ uc,flat _ q.property,sub_self]
    · change value (J.X ∘ K.curve) (J.L ∘ K.curve) w u = 0 at eq
      simp only [value,Function.comp_apply] at hit eq
      rw [map_sub,map_sub]
      linarith only [hit,eq]
  · exact ⟨q,mem,hit⟩

end
end Tame.Support
end

/-! ## Intrexagon.ResidualTests -/
section

/-!
# Persistence for closed tests and approximation for open tests

For a second-countable space of data, the same residual set works for
all limiting data at once. This is useful even when the limiting data
include an arbitrary real direction or parameter.
-/
namespace Tame.Generic
open Filter Topology TopologicalSpace Set
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem persists {S : Set X} (h : IsClosed S) :
    ∀ᶠ x in residual X, x ∈ S → S ∈ 𝓝 x := by
  have d : Dense (frontier S)ᶜ := by
    intro x
    rw [closure_compl,interior_frontier h]
    exact id
  filter_upwards [residual_of_dense_open isClosed_frontier.isOpen_compl d] with x hx inS
  exact mem_interior_iff_mem_nhds.mp (show x ∈ interior S from
    (self_sdiff_frontier S) ▸ (show x ∈ S \ frontier S from ⟨inS,hx⟩))

theorem closes {S : Set X} (h : IsOpen S) :
    ∀ᶠ x in residual X, x ∈ closure S → x ∈ S := by
  filter_upwards [persists h.isClosed_compl] with x hx inCl
  by_contra no
  exact (mem_closure_iff_nhds.mp inCl _ (hx no)).elim fun _ m => m.1 m.2

def Approximates (R : X → Y → Prop) (x : X) :=
  ∀ y : Y, (∀ W ∈ 𝓝 y, ∃ᶠ q in 𝓝 x, ∃ w ∈ W, R q w) →
    ∃ᶠ w in 𝓝 y, R x w

theorem approximate [SecondCountableTopology Y] {R : X → Y → Prop}
    (op : ∀ W : Set Y, IsOpen W → IsOpen {q | ∃ w ∈ W, R q w}) :
    ∀ᶠ x in residual X, Approximates R x := by
  obtain ⟨B,c,_,base⟩ := exists_countable_basis Y
  have each : ∀ᶠ x in residual X, ∀ V ∈ B,
      x ∈ closure {q | ∃ w ∈ V, R q w} → ∃ w ∈ V, R x w :=
    (eventually_countable_ball c).mpr fun V hv => closes (op V (base.isOpen hv))
  filter_upwards [each] with x hx y lim
  refine frequently_iff.mpr fun {W} hw => ?_
  obtain ⟨V,vb,yv,vw⟩ := base.mem_nhds_iff.mp hw
  have inc : x ∈ closure {q | ∃ w ∈ V, R q w} := by
    rw [mem_closure_iff_nhds]
    exact fun _ us => frequently_iff.mp (lim _ ((base.isOpen vb).mem_nhds yv)) us
  obtain ⟨w,wv,h⟩ := hx _ vb inc
  exact ⟨w,vw wv,h⟩

theorem Approximates.sequence {R : X → Y → Prop} {x : X} (h : Approximates R x)
    {y : Y} {u : ℕ → X} {v : ℕ → Y} (cx : Tendsto u atTop (𝓝 x))
    (cy : Tendsto v atTop (𝓝 y)) (e : ∀ᶠ n in atTop, R (u n) (v n)) :
    ∃ᶠ w in 𝓝 y, R x w := by
  apply h
  intro W w
  apply cx.frequently
  exact (((cy.eventually w).and e).mono fun i hi => ⟨v i,hi.1,hi.2⟩).frequently

end
end Tame.Generic
end

/-! ## Intrexagon.ChooseCamera -/
section

/-!
# Coordinates for a planar viewing family

Normalize a covector to vanish on the viewing direction n and be one
on the vector v to the central point. In particular the denominator
stays constant when a viewer moves on that line.
-/
namespace Tame.Level
open Support Placed Set
noncomputable section

def Frame (J : Camera) : Space →ₗ[ℝ] ℝ × ℝ × ℝ :=
  J.L.toLinearMap.prod (J.X.toLinearMap.prod J.Y.toLinearMap)

theorem dimension : Module.finrank ℝ Space = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
  simp [Space,Module.finrank_prod]

theorem full_frame {J : Camera} {n v : Space}
    (yv : J.Y v = 0) (yn : J.Y n = 0) (ny : J.Y ≠ 0)
    (lv : J.L v = 1) (ln : J.L n = 0) (xn : J.X n = 1) : Faithful J := by
  obtain ⟨w,hw⟩ : ∃ w, J.Y w ≠ 0 := by
    by_contra! a
    exact ny (ContinuousLinearMap.ext a)
  have onto : Function.Surjective (Frame J) := by
    rintro ⟨a,b,c⟩
    let w' := (c / J.Y w) • w
    have cw : J.Y w' = c := by simp [w',hw]
    let v' := w' + (a-J.L w') • v
    have hv : J.L v' = a := by simp [v',lv]
    have cv : J.Y v' = c := by simp [v',yv,cw]
    refine ⟨v' + (b-J.X v') • n,?_⟩
    simp [Frame,hv,cv,yn,ln,xn]
  have inj : Function.Injective (Frame J) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mpr onto
  intro i li xi yi
  apply inj
  simp [Frame,li,xi,yi]

theorem normalized {V : Submodule ℝ Space} {v : Space} (h : v ∉ V) :
    ∃ L : View.Form, L v = 1 ∧ ∀ n ∈ V, L n = 0 := by
  obtain ⟨f,ne,sub⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨(f v)⁻¹ • f.toContinuousLinearMap,?_,?_⟩
  · exact inv_mul_cancel₀ ne
  intro n m
  change (f v)⁻¹ * f n = 0
  rw [show f n = 0 from sub m,mul_zero]

theorem choose_camera {v n : Space} (nn : n ≠ 0) (nv : v ∉ Submodule.span ℝ {n})
    {Y : View.Form} (yv : Y v = 0) (yn : Y n = 0) (ny : Y ≠ 0) :
    ∃ J : Camera, J.Y = Y ∧ J.L v = 1 ∧ J.L n = 0 ∧ J.X n = 1 ∧ Faithful J := by
  obtain ⟨L,lv,kill⟩ := normalized nv
  obtain ⟨X,xn,_⟩ := normalized (V := ⊥) (v := n) (by simpa using nn)
  have ln := kill n (Submodule.subset_span (mem_singleton n))
  exact ⟨⟨L,X,Y⟩,rfl,lv,ln,xn,full_frame (v := v) (n := n) yv yn ny lv ln xn⟩

theorem normal_two (v n : Space) :
    ∃ Y : View.Form, Y v = 0 ∧ Y n = 0 ∧ Y ≠ 0 := by
  classical
  have lt : Submodule.span ℝ ({v,n} : Set Space) ≠ ⊤ := by
    have sz : ({v,n} : Set Space).toFinset.card ≤ 2 := by
      by_cases e : v = n
      · simp [e]
      simp [e]
    have aux := (finrank_span_le_card (R := ℝ) ({v,n} : Set Space)).trans sz
    intro eq
    rw [eq,finrank_top,finrank_euclideanSpace_fin] at aux
    contradiction
  rw [ne_eq,Submodule.eq_top_iff'] at lt
  push Not at lt
  obtain ⟨w,off⟩ := lt
  obtain ⟨Y,yw,k⟩ := normalized off
  refine ⟨Y,k _ (Submodule.subset_span (by simp)),k _ (Submodule.subset_span (by simp)),?_⟩
  rintro rfl
  simp at yw

end
end Tame.Level
end

/-! ## Intrexagon.Vary -/
section

/-!
# From the support-line test to horizontal mobility

Work with restricted sets of marks and a common level. The horizontal
coordinate can be shifted and reflected after the viewer has been chosen.
-/
namespace Tame.Support
open Placed Horizontal Set Filter Topology
noncomputable section

def reframe (J : Camera) (s r : ℝ) : Camera :=
  ⟨J.L, s • (J.X - r • J.L), J.Y⟩

def through (J : Camera) (K : Knot) (p x : ℝ) : Line :=
  (x,J.X (K.curve p) - x*J.L (K.curve p))

def signed (J : Camera) (K : Knot) (p x u : ℝ) :=
  J.X (ray K p u) - x*J.L (ray K p u)

def change (x s r : ℝ) := s * (x-r)

variable {J : Camera} {K : Knot} {s r p x z t u : ℝ} {S : Set ℝ}

theorem through_apply (J : Camera) (K : Knot) (p x u : ℝ) :
    value (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) u = signed J K p x u := by
  simp [through,value,signed,ray]
  ring

theorem frame_signed (J : Camera) (K : Knot) (p x s r u : ℝ) :
    signed (reframe J s r) K p (change x s r) u = s * signed J K p x u := by
  simp [signed,reframe,change]
  ring

theorem reframed (h : AtPlane J K p t x z) (s r : ℝ) :
    AtPlane (reframe J s r) K p t (change x s r) z := by
  refine ⟨h.height,h.denom,?_,h.level⟩
  simp [reframe,change]
  rw [mul_left_comm,mul_sub,h.horiz,mul_left_comm z,h.denom,mul_one]

theorem positive (h : AtPlane J K p t x z) : 0 < J.L (ray K p t) :=
  pos_of_mul_pos_right (h.denom.symm ▸ (one_pos : (0:ℝ) < 1)) h.height.le

theorem on_line (h : AtPlane J K p t x z) : signed J K p x t = 0 := by
  unfold signed
  rw [← h.horiz,mul_right_comm z, h.denom,one_mul,sub_self]

def planeSites (J : Camera) (K : Knot) (p u : ℝ) : Pt :=
  ((J.L (ray K p u))⁻¹ * J.X (ray K p u), (J.L (ray K p u))⁻¹)

theorem lim_planeSites (h : AtPlane J K p t x z) :
    Tendsto (planeSites J K p) (𝓝 t) (𝓝 (x,z)) := by
  have a : Continuous (ray K p) := K.continuous.sub continuous_const
  have l := (J.L.continuous.comp a).tendsto t
  have v := l.inv₀ (positive h).ne'
  have eq : (J.L (ray K p t))⁻¹ = z := by
    exact (eq_inv_of_mul_eq_one_left h.denom).symm
  simp only [Function.comp_apply] at v
  rw [eq] at v
  have hor := v.mul ((J.X.continuous.comp a).tendsto t)
  simp only [Function.comp_apply] at hor
  rw [h.horiz] at hor
  exact hor.prodMk_nhds v

theorem site (h : signal J K p u = 0) (pos : 0 < J.L (ray K p u)) :
    AtPlane J K p u (planeSites J K p u).1 (planeSites J K p u).2 :=
  ⟨inv_pos.mpr pos,inv_mul_cancel₀ pos.ne',rfl,h⟩

theorem mobility (h : AtPlane J K p t x z)
    (flat : ∀ i ∈ S, signal J K p i = 0)
    (a : ∃ᶠ i in 𝓝 t, i ∈ S ∧ signed J K p x i < 0)
    (b : ∃ᶠ i in 𝓝 t, i ∈ S ∧ 0 < signed J K p x i) :
    Movable (sites J K p S) (x,z) := by
  have near : ∀ᶠ i in 𝓝 t, 0 < J.L (ray K p i) :=
    ((J.L.continuous.comp (K.continuous.sub (continuous_const (y := K.curve p)))).tendsto
      t).eventually (lt_mem_nhds (positive h))
  constructor
  · rw [frequently_iff]
    intro U hu
    obtain ⟨i,⟨iu,ip⟩,is,neg⟩ :=
      frequently_iff.mp a (inter_mem (lim_planeSites h hu) near)
    refine ⟨_,iu,⟨i,is,site (flat i is) ip⟩,?_⟩
    simp only [planeSites,← div_eq_inv_mul]
    exact (div_lt_iff₀ ip).mpr (sub_neg.mp neg)
  · rw [frequently_iff]
    intro U hu
    obtain ⟨i,⟨iu,ip⟩,is,pos⟩ :=
      frequently_iff.mp b (inter_mem (lim_planeSites h hu) near)
    refine ⟨_,iu,⟨i,is,site (flat i is) ip⟩,?_⟩
    simp only [planeSites,← div_eq_inv_mul]
    exact (lt_div_iff₀ ip).mpr (sub_pos.mp pos)

theorem Varies.moves (h : AtPlane J K p t x z) (flat : ∀ i ∈ S, signal J K p i = 0)
    (m : Varies (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) S t)
    (ns : s ≠ 0) (r : ℝ) :
    Movable (sites (reframe J s r) K p S) (change x s r,z) := by
  simp only [Varies,through_apply] at m
  apply mobility (reframed h s r) flat
  · simp only [frame_signed]
    rcases ns.lt_or_gt with n|q
    · exact m.2.mono fun _ i => ⟨i.1,mul_neg_of_neg_of_pos n i.2⟩
    · exact m.1.mono fun _ i => ⟨i.1,mul_neg_of_pos_of_neg q i.2⟩
  · simp only [frame_signed]
    rcases ns.lt_or_gt with n|q
    · exact m.1.mono fun _ i => ⟨i.1,mul_pos_of_neg_of_neg n i.2⟩
    · exact m.2.mono fun _ i => ⟨i.1,mul_pos q i.2⟩

end
end Tame.Support
end

/-! ## Intrexagon.Pivot -/
section

/-!
# Supplying the shear by moving the viewer on an actual interval

An arbitrarily near viewer off a given line can approach from either
side. Choose the horizontal orientation to give positive shear. Continuity
of the viewing arc fills in the shear values, even for a disconnected set
of generic viewer parameters.
-/
namespace Tame.Support
open Placed Horizontal Filter Topology Set
noncomputable section

variable {K : Knot} {J : Camera} {U : Set ℝ} {p : ℝ}

theorem pivot_of_plus (hu : U ∈ 𝓝 p) (flat : ∀ i ∈ U, signal J K p i = 0)
    (plus : Plus (fun u => (tilt J K p u).1) p) :
    Pivot (viewers J K p U) := by
  have mr : Continuous (ray K p) := K.continuous.sub continuous_const
  let s (u : ℝ) := (tilt J K p u).1
  let e (u : ℝ) := (tilt J K p u).2
  have cs : Continuous s := (J.X.continuous.comp mr).neg
  have ce : Continuous e := J.L.continuous.comp mr
  have es : s p = 0 := by simp [s,tilt,ray]
  have ee : e p = 0 := by simp [e,tilt,ray]
  refine ⟨base_mem J K (mem_of_mem_nhds hu),?_⟩
  intro W hW
  have ew : e ⁻¹' W ∈ 𝓝 p := (ce.tendsto p) (by rwa [ee])
  obtain ⟨a,b,hp,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu ew)
  obtain ⟨u,um,up⟩ := frequently_iff.mp plus (Ioo_mem_nhds hp.1 hp.2)
  change 0 < s u at up
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds up)]
    with z zp zu
  have bet : z ∈ Icc (s p) (s u) := ⟨es.trans_le (le_of_lt zp),le_of_lt zu⟩
  obtain ⟨q,hq,eq⟩ := isPreconnected_Ioo.intermediate_value hp um cs.continuousOn bet
  exact ⟨e q,(sub hq).2,q,(sub hq).1,flat q (sub hq).1,Prod.ext eq rfl⟩

theorem pivot_of_near (hu : U ∈ 𝓝 p) (flat : ∀ i ∈ U, signal J K p i = 0)
    (x : ℝ) (n : ∃ᶠ u in 𝓝 p, signed J K p x u ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ Pivot (viewers (reframe J s x) K p U) := by
  by_cases a : ∃ᶠ u in 𝓝 p, signed J K p x u < 0
  · refine ⟨1,one_ne_zero,pivot_of_plus hu flat ?_⟩
    apply a.mono
    intro u h
    simpa [tilt,reframe,signed] using h
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,pivot_of_plus hu flat ?_⟩
    apply (n.and_eventually (not_frequently.mp a)).mono
    intro u h
    have pos : 0 < signed J K p x u := lt_of_le_of_ne (le_of_not_gt h.2) (Ne.symm h.1)
    simpa [tilt,reframe,signed] using pos

end
end Tame.Support
end

/-! ## Intrexagon.Positions -/
section

/-!
# The four horizontal marks on the original knot

A restriction on a mark need only agree locally with a member of the
countable family for the support-line test. In particular one may
shrink to a small source interval after choosing a generic viewer.
-/
namespace Tame.Support
open Placed Horizontal Filter Topology Set
noncomputable section

structure Mark (J : Camera) (K : Knot) (p : ℝ) (𝒮 : Set (Set ℝ))
    (S : Set ℝ) (i x a : ℝ) : Prop where
  on : AtPlane J K p i x a
  mem : i ∈ S
  flat : ∀ u ∈ S, signal J K p u = 0
  germ : ∃ R ∈ 𝒮, ∀ᶠ u in 𝓝 i, u ∈ S ↔ u ∈ R

variable {K : Knot} {J : Camera} {U S T A B D E : Set ℝ} {𝒮 : Set (Set ℝ)}
  {p x y i j k l a b c d s r : ℝ}

theorem Mark.site (h : Mark J K p 𝒮 S i x a) (s r : ℝ) :
    (change x s r,a) ∈ sites (reframe J s r) K p S :=
  ⟨i,h.mem,reframed h.on s r⟩

theorem Mark.touch (h : Mark J K p 𝒮 S i x a) (ns : s ≠ 0)
    (fixed : ¬ Movable (sites (reframe J s r) K p S) (change x s r,a)) :
    ∃ R ∈ 𝒮, Touch (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) R i := by
  obtain ⟨R,m,eq⟩ := h.germ
  refine ⟨R,m,(eq.self_of_nhds).mp h.mem,?_,?_⟩
  · rw [through_apply]
    exact on_line h.on
  · rintro ⟨f,g⟩
    apply fixed
    refine Varies.moves h.on h.flat ?_ ns r
    exact ⟨(f.and_eventually eq).mono (fun _ z => ⟨z.2.mpr z.1.1,z.1.2⟩),
      (g.and_eventually eq).mono (fun _ z => ⟨z.2.mpr z.1.1,z.1.2⟩)⟩

theorem Clean.movable (h : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) 𝒮 p)
    (m : Mark J K p 𝒮 S i x a) (n : Mark J K p 𝒮 T j x b)
    (ne : a ≠ b) (ns : s ≠ 0) (r : ℝ) :
    Movable (sites (reframe J s r) K p S) (change x s r,a) ∨
      Movable (sites (reframe J s r) K p T) (change x s r,b) := by
  by_contra! bad
  obtain ⟨R,Rm,u⟩ := m.touch ns bad.1
  obtain ⟨W,Wm,v⟩ := n.touch ns bad.2
  have nz := (positive m.on).ne'
  have sep : J.L (K.curve i) ≠ J.L (K.curve j) := by
    intro eq
    apply ne
    have z := n.on.denom
    have rel : J.L (ray K p j) = J.L (ray K p i) := by simp [ray,eq]
    rw [rel] at z
    apply mul_right_cancel₀ nz
    exact m.on.denom.trans z.symm
  have center : value (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) p = 0 := by
    simp [through_apply,signed,ray]
  exact (h.one Rm Wm center sep u.mem v.mem u.eq v.eq).elim u.fixed v.fixed

private theorem rich_of_pairs {a b c d : Prop} (ab : a ∨ b) (ac : a ∨ c) (ad : a ∨ d)
    (bc : b ∨ c) (db : d ∨ b) (cd : c ∨ d) : rich a b c d := by
  by_cases ha : a
  · by_cases hb : b
    · exact cd.elim (fun hc => Or.inl ⟨ha,hb,hc⟩) (fun hd => Or.inr (Or.inl ⟨ha,hb,hd⟩))
    exact Or.inr (Or.inr (Or.inl ⟨ha,bc.resolve_left hb,db.resolve_right hb⟩))
  exact Or.inr (Or.inr (Or.inr ⟨ab.resolve_left ha,ac.resolve_left ha,ad.resolve_left ha⟩))

theorem Clean.common (h : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) 𝒮 p)
    (ma : Mark J K p 𝒮 A i x a) (mb : Mark J K p 𝒮 B j x b)
    (mc : Mark J K p 𝒮 E k x c) (md : Mark J K p 𝒮 D l x d)
    (ac : a < c) (db : d < b) (ab : a ≠ b) (ad : a ≠ d) (bc : b ≠ c) (cd : c ≠ d)
    (ns : s ≠ 0) (v : Pivot (viewers (reframe J s x) K p U)) :
    Achieved (reframe J s x) K p U A B E D := by
  have va := ma.site s x
  have vb := mb.site s x
  have vc := mc.site s x
  have vd := md.site s x
  have m₁ := h.movable ma mb ab ns x
  have m₂ := h.movable ma mc ac.ne ns x
  have m₃ := h.movable ma md ad ns x
  have m₄ := h.movable mb mc bc ns x
  have m₅ := h.movable md mb db.ne ns x
  have m₆ := h.movable mc md cd ns x
  simp only [change,sub_self,mul_zero] at va vb vc vd m₁ m₂ m₃ m₄ m₅ m₆
  exact (same v va vb vc vd (rich_of_pairs m₁ m₂ m₃ m₄ m₅ m₆) ac db ad bc).achieved

theorem Clean.apart (h : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) 𝒮 p)
    (ma : Mark J K p 𝒮 A i x a) (mb : Mark J K p 𝒮 B j y b)
    (mc : Mark J K p 𝒮 E k x c) (md : Mark J K p 𝒮 D l y d)
    (ac : a < c) (db : d < b) (xy : x ≠ y) (pu : p ∈ U) :
    ∃ s : ℝ, Achieved (reframe J s x) K p U A B E D := by
  have choice : ∃ s : ℝ, s ≠ 0 ∧ change y s x < change x s x := by
    rcases xy.lt_or_gt with l|r
    · exact ⟨-1,by norm_num,by simp [change]; linarith only [l]⟩
    · exact ⟨1,one_ne_zero,by simp [change,r]⟩
  obtain ⟨s,ns,lt⟩ := choice
  exact ⟨s,(different (base_mem _ _ pu) (ma.site s x) (mb.site s x) (mc.site s x) (md.site s x)
    (h.movable ma mc ac.ne ns x) (h.movable md mb db.ne ns x) lt ac db).achieved⟩

end
end Tame.Support
end

/-! ## Intrexagon.Keep -/
section

/-!
# Retaining the available signs at every mark

There are only four possible restrictions at a mark. Imposing both
available signs whenever they occur avoids a dependence of the family
on the choices later made in the transverse test.
-/
namespace Tame.Support
open Placed Horizontal Filter Topology Set
noncomputable section

def keep (g : ℝ → ℝ) (i : ℝ) : Set ℝ :=
  {v | g v = 0 ∧ (Plus g i → Plus g v) ∧ (Minus g i → Minus g v)}

def family (g : ℝ → ℝ) := range (keep g)

theorem family_countable (g : ℝ → ℝ) : (family g).Countable := by
  classical
  let F (p : Bool × Bool) := {u | g u = 0 ∧ (p.1 = true → Plus g u) ∧
    (p.2 = true → Minus g u)}
  apply (countable_range F).mono
  rintro _ ⟨i,rfl⟩
  refine ⟨(decide (Plus g i),decide (Minus g i)),?_⟩
  simp [F,keep]

variable {K : Knot} {J : Camera} {W I : Set ℝ} {i j k l p a b c d x y : ℝ}

theorem Faithful.distinct (f : Faithful J) (m : AtPlane J K p i x a)
    (n : AtPlane J K p j x b) (ij : i < j) (ji : j < i+1) : a ≠ b := by
  rintro rfl
  have off : ray K p i - ray K p j = 0 := by
    apply f
    · rw [map_sub,sub_eq_zero]
      exact mul_left_cancel₀ m.height.ne' (m.denom.trans n.denom.symm)
    · rw [map_sub,sub_eq_zero]
      exact mul_left_cancel₀ m.height.ne' (m.horiz.trans n.horiz.symm)
    · rw [map_sub,show J.Y (ray K p i) = 0 from m.level,
        show J.Y (ray K p j) = 0 from n.level,sub_zero]
  apply Ray.knot_distinct K ij ji
  have eq : K.curve i - K.curve p = K.curve j - K.curve p := sub_eq_zero.mp off
  exact sub_left_inj.mp eq

theorem mark_near (on : AtPlane J K p i x a) (h : W ∈ 𝓝 i) :
    Mark J K p (family (signal J K p)) (keep (signal J K p) i ∩ W) i x a := by
  refine ⟨on,⟨⟨on.level,id,id⟩,mem_of_mem_nhds h⟩,fun _ q => q.1.1,
    keep (signal J K p) i,mem_range_self _,?_⟩
  filter_upwards [h] with u hu
  exact ⟨fun q => q.1,fun q => ⟨q,hu⟩⟩

structure Ordered (i j k l p : ℝ) : Prop where
  ij : i < j
  jk : j < k
  kl : k < l
  lp : l < p
  pi : p < i+1

structure Linked (J : Camera) (K : Knot) (i j k l p : ℝ) : Prop extends Ordered i j k l p where
  two : ∃ x y a b c d, AtPlane J K p i x a ∧ AtPlane J K p j y b ∧ AtPlane J K p k x c ∧
    AtPlane J K p l y d ∧ a < c ∧ d < b

structure Ready (J : Camera) (K : Knot) (I : Set ℝ) (p : ℝ) : Prop where
  faithful : Faithful J
  room : I ∈ 𝓝 p
  off : ∀ x, ∃ᶠ u in 𝓝 p, signed J K p x u ≠ 0
  flat : ∀ u ∈ I, signal J K p u = 0
  clean : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) (family (signal J K p)) p

theorem Ready.arrange (h : Ready J K I p) (z : Linked J K i j k l p)
    {A B E D U : Set ℝ} (a : A ∈ 𝓝 i) (b : B ∈ 𝓝 j) (c : E ∈ 𝓝 k)
    (d : D ∈ 𝓝 l) (u : U ∈ 𝓝 p) (sub : U ⊆ I) :
    ∃ J' : Camera, signal J' K p = signal J K p ∧ Achieved J' K p U
      (keep (signal J K p) i ∩ A) (keep (signal J K p) j ∩ B)
      (keep (signal J K p) k ∩ E) (keep (signal J K p) l ∩ D) := by
  obtain ⟨x,y,r,s,t,w,o₁,o₂,o₃,o₄,ac,db⟩ := z.two
  have m₁ := mark_near o₁ a
  have m₂ := mark_near o₂ b
  have m₃ := mark_near o₃ c
  have m₄ := mark_near o₄ d
  rcases eq_or_ne x y with eq|ne
  · subst y
    obtain ⟨v,nv,ev⟩ := pivot_of_near u (fun _ e => h.flat _ (sub e)) x (h.off x)
    have ij := z.ij
    have jk := z.jk
    have kl := z.kl
    have lp := z.lp
    have pi := z.pi
    refine ⟨reframe J v x,rfl,h.clean.common m₁ m₂ m₃ m₄ ac db ?_ ?_ ?_ ?_ nv ev⟩
    · exact h.faithful.distinct o₁ o₂ ij (by linarith)
    · exact h.faithful.distinct o₁ o₄ (by linarith) (by linarith)
    · exact h.faithful.distinct o₂ o₃ jk (by linarith)
    · exact h.faithful.distinct o₃ o₄ kl (by linarith)
  · obtain ⟨v,w⟩ := h.clean.apart m₁ m₂ m₃ m₄ ac db ne (mem_of_mem_nhds u)
    exact ⟨reframe J v x,rfl,w⟩

end
end Tame.Support
end

end
