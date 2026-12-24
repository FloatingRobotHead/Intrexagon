module

public import Tame.ThinFrames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section

variable {τ w : ℝ}

theorem clock_injective (hs : w < 1/2) : Function.Injective (clock (τ := τ) w) := by
  intro x y eq
  have a : x.1.1.val = y.1.1.val := congrFun eq 0
  have b : x.1.1.val + x.1.2.val = y.1.1.val + y.1.2.val := congrFun eq 2
  have c : x.1.1.val + gap w x false = y.1.1.val + gap w y false := congrFun eq 1
  have d : x.1.1.val+x.1.2.val+gap w x true = y.1.1.val+y.1.2.val+gap w y true := congrFun eq 3
  refine Prod.ext (Prod.ext (Subtype.ext a) (Subtype.ext (by linarith))) ?_
  funext i
  have e : gap w x i = gap w y i := by cases i <;> linarith
  exact Subtype.ext (mul_left_cancel₀ (show 1-2*w ≠ 0 by linarith) (add_left_cancel e))

end
end Tame.Ray.Box

end
