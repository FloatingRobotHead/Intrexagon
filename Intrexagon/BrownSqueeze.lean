module

public import Intrexagon.BrownSew

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

def bend (r t : ℝ) := min t (max (r/2 + (r/2)*t) (r + (2-r)*(t-1)))

theorem bend_small (p : 0 < r) {t} (l : t ≤ r/2) (k : 0 ≤ t) : bend r t = t :=
  min_eq_left (le_max_of_le_left (by nlinarith))

theorem bend_far (l : r < 1) {t : ℝ} (k : 2 ≤ t) : bend r t = t :=
  min_eq_left (le_max_of_le_right (by nlinarith))

theorem bend_one (l : r < 1) : bend r 1 = r := by
  unfold bend
  rw [show r/2+r/2*1=r by ring,show r+(2-r)*(1-1)=r by ring,max_self,min_eq_right l.le]

theorem bend_cont (r : ℝ) : Continuous (bend r) := by unfold bend; fun_prop

theorem bend_strict (p : 0 < r) (l : r < 1) : StrictMono (bend r) :=
  fun x y xy => min_lt_min xy (max_lt_max (by nlinarith) (by nlinarith))

def adjust (r : ℝ) (x : V) := (bend r ‖x‖ / ‖x‖) • x

omit [NormedSpace ℝ V] in
theorem bend_zero (p : 0 < r) : bend r 0 = 0 := bend_small p (by positivity) le_rfl

theorem adjust_eq (e : bend r ‖x‖ = ‖x‖) : adjust r x = x := by
  rcases eq_or_ne x 0 with k|k
  · simp [k,adjust]
  rw [adjust,e,div_self (norm_ne_zero_iff.mpr k),one_smul]

theorem adjust_norm (p : 0 < r) (l : r < 1) (x : V) : ‖adjust r x‖ = bend r ‖x‖ := by
  rcases eq_or_ne x 0 with k|k
  · simp [k,adjust,bend_zero p]
  have a : 0 ≤ bend r ‖x‖ := (bend_zero p).symm.le.trans
    ((bend_strict p l).monotone (norm_nonneg _))
  rw [adjust,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr k)]

theorem adjust_cont (p : 0 < r) : Continuous (adjust r : V → V) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with k|k
  · subst x
    apply continuousAt_id.congr
    filter_upwards [ball_mem_nhds (0:V) (half_pos p)] with y m
    rw [mem_ball,dist_zero_right] at m
    exact (adjust_eq (bend_small p m.le (norm_nonneg _))).symm
  exact (((bend_cont r).comp continuous_norm).continuousAt.div continuousAt_id.norm
    (norm_ne_zero_iff.mpr k)).smul continuousAt_id

theorem adjust_bij (p : 0 < r) (l : r < 1) : Bijective (adjust r : V → V) := by
  constructor
  · intro x y e
    have t : ‖x‖ = ‖y‖ := (bend_strict p l).injective (by
      rw [← adjust_norm p l,← adjust_norm p l,e])
    by_cases n : ‖y‖ = 0
    · exact (norm_eq_zero.mp (t.trans n)).trans (norm_eq_zero.mp n).symm
    have pos : 0 < bend r ‖y‖ := (bend_zero p) ▸
      bend_strict p l ((norm_nonneg _).lt_of_ne (Ne.symm n))
    rw [adjust,adjust,t] at e
    have u := congrArg (fun z => (bend r ‖y‖ / ‖y‖)⁻¹ • z) e
    simpa only [inv_smul_smul₀ (div_ne_zero pos.ne' n)] using u
  intro z
  rcases eq_or_ne z 0 with k|k
  · exact ⟨z,by simp [k,adjust]⟩
  let R := max 2 ‖z‖
  have h : 2 ≤ R := le_max_left _ _
  have le : ‖z‖ ≤ R := le_max_right _ _
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (f := bend r) (by linarith : (0:ℝ) ≤ R)
    (bend_cont r).continuousOn (show ‖z‖ ∈ Icc (bend r 0) (bend r R) by
      rw [bend_zero p,bend_far l h]; exact ⟨norm_nonneg _,le⟩)
  have t0 : t ≠ 0 := fun u => norm_ne_zero_iff.mpr k (e.symm.trans (by rw [u,bend_zero p]))
  refine ⟨(t/‖z‖) • z,?_⟩
  have ne := norm_ne_zero_iff.mpr k
  have w : ‖(t/‖z‖) • z‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg ht.1 (norm_nonneg _)),div_mul_cancel₀ _ ne]
  rw [adjust,w,e,smul_smul,show ‖z‖/t * (t/‖z‖) = 1 by field_simp,one_smul]

end
end Tame.Brown

end
