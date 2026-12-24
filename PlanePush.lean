module

public import PushOpen
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Metric
local notation "E" => ℝ × ℝ

private theorem far_point (t : ℝ) : ∃ y : E, t < ‖y‖ := by
  refine ⟨(|t|+1,0),lt_of_lt_of_le ?_ (norm_fst_le _)⟩
  change t < ‖|t|+1‖
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self t]

theorem plane_push {K : Set E} (hc : IsCompact K)
    (conn : ∀ a ∉ K, ∀ b ∉ K, JoinedIn Kᶜ a b)
    {Z : Set E} (hz : Z.Finite) (dis : Disjoint Z K) (R : ℝ) :
    ∃ h : E ≃ₜ E, EqOn h id K ∧ ∀ z ∈ Z, h z ∉ closedBall 0 R := by
  obtain ⟨L,hL⟩ := hc.isBounded.exists_norm_le
  obtain ⟨y,hy⟩ := far_point (max L R)
  refine push_finite_to_open hc.isClosed isClosed_closedBall.isOpen_compl ?_ hz dis
  intro x hx
  refine ⟨y,?_,conn x hx y (fun h => (max_lt_iff.mp hy).1.not_ge (hL _ h))⟩
  simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using (max_lt_iff.mp hy).2

end Tame

end
