module

public import Intrexagon.TurnPath
public import AmbientTransfer
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turn
open Set Function Topology Filter Bornology Metric
noncomputable section

def south : Strip := (-1,0)
def north : Strip := (1,0)
theorem align {w : Space} (nw : w ≠ 0) :
    ∃ A : Strip ≃L[ℝ] Space, A north = w ∧ A south = -w := by
  let v := toR3L.symm north
  have nv : v ≠ 0 := toR3L.symm.map_ne_zero_iff.mpr (by simp [north])
  let a := ‖w‖/‖v‖
  have pa : 0 < a := div_pos (norm_pos_iff.mpr nw) (norm_pos_iff.mpr nv)
  let B := (LinearEquiv.smulOfNeZero ℝ Space a pa.ne').toContinuousLinearEquiv
  have eq : ‖B v‖ = ‖w‖ := by
    change ‖a • v‖ = _
    rw [norm_smul,Real.norm_of_nonneg pa.le]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nv)
  let R := (ℝ ∙ (B v-w))ᗮ.reflection.toContinuousLinearEquiv
  let A := (toR3L.symm.trans B).trans R
  have e : A north = w := Submodule.reflection_sub eq
  refine ⟨A,e,?_⟩
  rw [show south = -north by simp [north,south],map_neg,e]

end
end Tame.Turn

end
