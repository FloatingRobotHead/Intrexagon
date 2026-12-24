module

public import Intrexagon.MatchSequence

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable def Tame.Double.circle : Set Tame.Double.Sphere := OnePoint.some '' Tame.roundCircle

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {b u : ℝ} {d e : Plane → R3} {j : Sphere → Sphere} {y : R3} {z : Plane}
open Tame.Cut
attribute [local instance] Double.metric
open WeakSakuma.Puncture

def north : Space := !₂[0,1,0]

theorem on_round (p : Space) : p ∈ Tame.roundCircle ↔ p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0 := by
  rw [← toR3.injective.mem_set_image,toR3_round]
  rfl

theorem swap_round (p : Space) :
    Puncture.swap north p ∈ Double.circle ↔ p 1 = 1/2 ∧ p 2 = 0 := by
  by_cases e : p = north
  · rw [e,swap_self]
    norm_num [Double.circle,north]
  rw [swap_of_ne e,Double.circle,OnePoint.coe_injective.mem_set_image,on_round]

  have via_dist (y : Space) (z : y 2 = 0) :
      y 0 ^ 2 + y 1 ^ 2 = 1 ↔ dist y north ^ 2 = 2 * -(y 1 - 1) := by
    rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    change _ ↔ ‖y 0 - 0‖ ^ 2 + ‖y 1 - 1‖ ^ 2 + ‖y 2 - 0‖ ^ 2 = _
    simp only [z,sub_zero,Real.norm_eq_abs,sq_abs]
    rw [sub_sq,mul_one,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
      ← add_assoc,← add_sub_assoc,sub_add_eq_add_sub,neg_sub,mul_sub,mul_one,sub_left_inj,
      show (2:ℝ) = 1 + 1 by norm_num,add_left_inj]
  have a : dist p north ≠ 0 := dist_ne_zero.mpr e
  have z : invAt north p 2 = 0 ↔ p 2 = 0 := by
    change (dist p north)⁻¹ ^ 2 * (p 2 - 0) + 0 = 0 ↔ _
    simp [a]
  rw [← z]
  apply and_congr_left
  intro h
  rw [via_dist _ h,dist_invAt]
  change (dist p north)⁻¹ ^ 2 = 2 * -((dist p north)⁻¹ ^ 2 * (p 1 - 1) + 1 - 1) ↔ _
  have nz := pow_ne_zero 2 (inv_ne_zero a)
  rw [add_sub_cancel_right,← mul_neg,mul_left_comm,left_eq_mul₀ nz]
  rw [neg_sub,mul_comm,← eq_div_iff (two_ne_zero : (2:ℝ) ≠ 0),sub_eq_iff_eq_add]
  nth_rw 1 [← add_halves (1:ℝ)]
  rw [add_right_inj,eq_comm]

def line : Set World := insert ∞ (range (fun s => (↑(ax s) : World)))

def unwrap : World ≃ₜ Sphere :=
  ((Homeomorph.addRight (0,(1/2:ℝ),0)).trans toR3.symm).onePointCongr.trans (involution north)

theorem line_round : unwrap '' line = Double.circle := by
  have m : unwrap ⁻¹' Double.circle = line := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      change (↑north : Sphere) ∈ Double.circle ↔ ∞ ∈ line
      simp [line,Double.circle,on_round,north]
    | coe y =>
      change Puncture.swap north (toR3.symm (y + (0,1/2,0))) ∈ Double.circle ↔ (↑y : World) ∈ line
      rw [swap_round]
      change y.2.1 + 1/2 = 1/2 ∧ y.2.2 + 0 = 0 ↔ _
      simp only [add_eq_right,add_zero,line,mem_insert_iff,OnePoint.coe_ne_infty,false_or,
        mem_range,OnePoint.coe_injective.eq_iff]
      constructor
      · rintro ⟨i,j⟩
        exact ⟨y.1,Prod.ext rfl (Prod.ext i.symm j.symm)⟩
      rintro ⟨s,rfl⟩
      exact ⟨rfl,rfl⟩
  rw [← m,image_preimage_eq _ unwrap.surjective]

end
end Tame.Matching

end
