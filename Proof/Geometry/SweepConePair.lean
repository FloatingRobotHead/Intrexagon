module

public import Tame.Displacement
public import Tame.Model

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Displacement
noncomputable section

variable {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)

include sec in

theorem sweep_horizontal_ratio {x y u v : ℝ} (hx : 0 < x) (hv : 0 < v)
    (ratio : v ≤ u) (i : Fin 6) (h : 0 < det (x,y) (f i)) :
    0 < det (u*x,v*y) (f i) := by
  have e : det (u*x,v*y) (f i) =
      v * det (x,y) (f i) + ((u-v)*x) * (f i).2 := by unfold det; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos hv h)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ratio) hx.le) (sec.first i).2.1)

include sec in

theorem sweep_vertical_ratio {x y u v : ℝ} (hy : 0 < y) (hu : 0 < u)
    (ratio : u ≤ v) (i : Fin 6) (h : 0 < det (f i) (x,y)) :
    0 < det (f i) (u*x,v*y) := by
  have e : det (f i) (u*x,v*y) =
      u * det (f i) (x,y) + ((v-u)*y) * (f i).1 := by unfold det; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos hu h)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ratio) hy.le) (sec.first i).1)

end
end Tame.Ray.Box.ConeTest

end
