module

public import Intrexagon.Sections
public import Intrexagon.BoxBall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Metric PL
noncomputable section

def notch (r : ℝ) (u : Z) : ℝ := max 0 (‖u‖ - r)

theorem notch_cont (r : ℝ) : Continuous (notch r) :=
  continuous_const.max (continuous_id.norm.sub continuous_const)

theorem notch_bounds {r : ℝ} (pr : 0 < r) {u : Z} (hu : u ∈ disk) :
    0 ≤ notch r u ∧ notch r u < 1 ∧ (notch r u = 0 ↔ ‖u‖ ≤ r) := by
  have n := disk_mem.mp hu
  refine ⟨le_max_left _ _,max_lt zero_lt_one (by linarith),?_⟩
  unfold notch
  rw [max_eq_left_iff,sub_nonpos]

theorem double_model {r : ℝ} (pr : 0 < r) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧ ∀ p,
      (‖G p‖ < 1 ↔ ‖p.2‖ < 1 ∧ -1 < p.1 ∧ p.1 < 1 ∧
        (‖p.2‖ < r ∨ p.1 < -notch r p.2 ∨ notch r p.2 < p.1)) ∧
      (‖G p‖ ≤ 1 ↔ p.2 ∈ disk ∧ -1 ≤ p.1 ∧ p.1 ≤ 1 ∧
        (p.1 ≤ -notch r p.2 ∨ notch r p.2 ≤ p.1)) := by
  let w (t : ℝ) := min 1 (r+|t|)
  have cw : Continuous w := continuous_const.min (continuous_const.add continuous_id.abs)
  have pw (t) : 0 < w t := lt_min zero_lt_one (add_pos_of_pos_of_nonneg pr (abs_nonneg _))
  obtain ⟨G,g,e⟩ := sections (fun t => (w t)⁻¹) (fun _ => 0)
    (cw.inv₀ (fun t => (pw t).ne')) continuous_const (fun t => inv_pos.mpr (pw t))
  refine ⟨G,g,fun p => ?_⟩
  rw [e,add_zero,box_open,box_closed,disk_mem]
  dsimp only
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pw _)).le,inv_mul_lt_iff₀ (pw _),
    inv_mul_le_iff₀ (pw _),mul_one,abs_le,abs_lt,disk_mem]
  have lo : ‖p.2‖ ≤ r + |p.1| ↔ p.1 ≤ -notch r p.2 ∨ notch r p.2 ≤ p.1 := by
    have e : notch r p.2 ≤ |p.1| ↔ ‖p.2‖ ≤ r + |p.1| := by
      unfold notch
      rw [max_le_iff,and_iff_right (abs_nonneg _),sub_le_iff_le_add,add_comm r]
    rw [← e,le_abs,or_comm,le_neg]
  have hi : ‖p.2‖ < r + |p.1| ↔
      ‖p.2‖ < r ∨ p.1 < -notch r p.2 ∨ notch r p.2 < p.1 := by
    rcases lt_or_ge ‖p.2‖ r with h|h
    · exact iff_of_true (by linarith [abs_nonneg p.1]) (Or.inl h)
    rw [add_comm,← sub_lt_iff_lt_add,lt_abs]
    unfold notch
    rw [max_eq_right (sub_nonneg.mpr h),or_iff_right h.not_gt,or_comm]
    simp only [lt_neg]
  dsimp only [w]
  rw [lt_min_iff,le_min_iff,hi,lo]
  constructor <;> constructor
  all_goals
    first
    | rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨c,a,b,d⟩
    | rintro ⟨c,a,b,d⟩; exact ⟨⟨a,b⟩,c,d⟩

end
end Tame.Stack

end
