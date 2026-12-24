module

public import Intrexagon.AffineRise
public import Intrexagon.LatticeApprox
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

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
