module

public import Intrexagon.Diamond
public import Intrexagon.TwoPlanes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turn
open Set Function Topology Metric WeakSakuma WeakSakuma.Puncture
open scoped OnePoint
noncomputable section

def track (K : Knot) : Set (OnePoint Space) := OnePoint.some '' range K.curve

theorem represent (K : Knot) (a t : ℝ) :
    ∃ u ∈ Ico a (a+1), K.curve u = K.curve t := by
  refine ⟨t - (⌊t-a⌋:ℝ) * 1,?_,K.periodic.sub_int_mul_eq _⟩
  rw [mul_one]
  exact ⟨by linarith [Int.floor_le (t-a)],by linarith [Int.lt_floor_add_one (t-a)]⟩

end
end Tame.Turn

end
