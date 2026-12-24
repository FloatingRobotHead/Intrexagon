module

public import Tame.TorusBase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram.StandardMatch
open Real Set
noncomputable section

def offset (u : ℝ) := (2*u-1) * √((1+u)/2)

def radiusGap (u : ℝ) := |offset u|

theorem radiusGap_continuous : Continuous radiusGap := by unfold radiusGap offset; fun_prop

theorem triple_offset (t : ℝ) : cos (3*t) = (2*cos (2*t)-1)*cos t := by
  rw [cos_two_mul,cos_three_mul]; ring

theorem offset_cos (t : ℝ) : offset (cos (2*t)) = (2*cos (2*t)-1)*|cos t| := by
  rw [offset,show (1+cos (2*t))/2 = cos t ^ 2 by
    rw [cos_two_mul,add_sub_cancel,mul_div_cancel_left₀ _ two_ne_zero],sqrt_sq_eq_abs]

theorem radiusGap_cos (t : ℝ) : radiusGap (cos (2*t))=|cos (3*t)| := by
  rw [radiusGap,offset_cos,triple_offset,abs_mul,abs_abs,abs_mul]

theorem radiusGap_vanishes {u : ℝ} (hu : -1≤u) :
    radiusGap u=0 ↔ u= -1 ∨ u=1/2 := by
  have n : 0 ≤ 1+u := by rw [add_comm]; exact neg_le_iff_add_nonneg.mp hu
  rw [radiusGap,abs_eq_zero,offset,mul_eq_zero,sqrt_eq_zero (div_nonneg n zero_le_two),or_comm,
    sub_eq_zero,eq_div_iff two_ne_zero,mul_comm 2 u,div_eq_zero_iff,or_iff_left two_ne_zero,
    add_comm,add_eq_zero_iff_eq_neg]

end
end Tame.Diagram.StandardMatch

end
