module

public import Tame.Realization
public import LateralSpan
public import MarkerOpen

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
variable {E Q F G T : Space} {X : Space →ₗ[ℝ] ℝ} {B : ℝ}

theorem Marker.transverse (m : Marker E Q F G T) (xt : X (T-E) = 0) :
    m.d.2.1 * X (G-E) = -(m.d.2.2.1 * X (F-E)) ∧
    m.d.2.1 * X (Q-E) = -((m.v.2.1*m.d.2.2.1 - m.v.2.2.1*m.d.2.1) * X (F-E)) := by
  have row {r : Coeff} (n : Normal r) : X (point E E F G r - E) =
      r.2.1 * X (G-E) + r.2.2.1 * X (F-E) := by
    rw [point_sub _ _ _ _ n,sub_self,smul_zero,zero_add,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,add_comm]
  have tip := row m.nd
  rw [m.ed,xt] at tip
  refine ⟨eq_neg_of_add_eq_zero_left tip.symm,?_⟩
  have red := row m.nv
  rw [m.ev] at red
  rw [red]
  linear_combination -m.v.2.1 * tip

theorem Marker.exists_bound (m : Marker E Q F G T) :
    ∃ B : ℝ, m.v.2.1*m.d.2.2.1 - m.v.2.2.1*m.d.2.1 < B*m.d.2.1 := by
  obtain ⟨B,lt⟩ := exists_gt ((m.v.2.1*m.d.2.2.1 - m.v.2.2.1*m.d.2.1)/m.d.2.1)
  exact ⟨B,(div_lt_iff₀ m.core.2.1.1).mp lt⟩

end Tame.Triangle

end
