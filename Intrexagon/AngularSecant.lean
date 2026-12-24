module

public import Intrexagon.AngularMotion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p a c d x y z u v w r : ℝ} {I : Set ℝ}
open Graph AffineMap
variable {g : ℝ → ℝ} {α β : ℝ} {M : NNReal}

theorem secant_pos (lip : LipschitzWith M g) (curve : ConvexOn ℝ I g)
    (m : p ∈ I) (v : y ∈ I) (x : ℝ) (pos : 0 < β) (lt : β < α) :
    α*(g x-g p) - β*(g y-g p) ≤ (M:ℝ)*|α*(x-p)-β*(y-p)| := by
  have a := pos.trans lt
  have s := (div_pos pos a).le
  have t := sub_nonneg.mpr ((div_le_one a).mpr lt.le)
  have c : g (lineMap p y (β/α)) ≤ lineMap (g p) (g y) (β/α) := by
    rw [lineMap_apply_module,lineMap_apply_module]
    exact curve.2 m v t s (sub_add_cancel _ _)
  have d := lip.dist_le_mul x (lineMap p y (β/α))
  rw [Real.dist_eq,Real.dist_eq] at d
  rw [← scaled_line a.ne',← scaled_line a.ne',abs_mul,abs_of_pos a,mul_left_comm (M:ℝ)]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub_left c _).trans ((le_abs_self _).trans d)) a.le

theorem secant (lip : LipschitzWith M g) (curve : ConvexOn ℝ I g)
    (m : p ∈ I) (u : x ∈ I) (v : y ∈ I) (h : 0 < β ∨ α < 0) (lt : β < α) :
    α*(g x-g p) - β*(g y-g p) ≤ (M:ℝ)*|α*(x-p)-β*(y-p)| := by
  rcases h with pos|neg
  · exact secant_pos lip curve m v x pos lt
  have e := secant_pos lip curve m u y (neg_pos.mpr neg) (neg_lt_neg lt)
  simpa only [neg_mul,sub_neg_eq_add,neg_add_eq_sub] using e

end
end Tame.Angle

end
