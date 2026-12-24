module

public import Tame.OrderedFamily
public import Tame.LineList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
open scoped RealInnerProductSpace
noncomputable section

variable {τ : ℝ}

def AheadHits (K : Knot) (x : FrameBase τ) (a b : Time) : Prop :=
  0 < ⟪travel K (x.1,a) - second K x.1, second K x.1 - first K x.1⟫ ∧
  0 < ⟪travel K (x.1,b) - second K x.1, second K x.1 - first K x.1⟫

theorem ahead_of_counted (K : Knot) (ht : 0 < τ) {z : Base τ} {r η ρ : ℝ} {P : Space}
    (small : η < ρ) (hr : 0 ≤ r) (g : ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r)
    (near : dist P (secant K z r) ≤ η) :
    0 < ⟪P - second K z,second K z - first K z⟫ := by
  have low := counted_ge (secant_isometry K ht z) (secant_mem K z) hr g
  have bound := real_inner_le_norm (secant K z r - P) (direction K z)
  rw [direction_norm K ht z,mul_one,← dist_eq_norm,dist_comm] at bound
  have e : secant K z r - P = r • direction K z - (P - second K z) := by
    unfold secant
    abel
  rw [e,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    direction_norm K ht z,one_pow,mul_one] at bound
  rw [scalar_direction K ht z,real_inner_smul_right]
  exact mul_pos (norm_pos_iff.mpr (secant_nonzero K ht z))
    (by linarith only [low,near,small,bound])

end
end Tame.Ray.Split

end
