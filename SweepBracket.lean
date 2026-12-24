module

public import MixedBracket
public import SweepRestrict

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}

open Mixed
variable {E : PlaneEquation A.P}

theorem Mixed.access_hit (b : Bool) {u : ℝ} (z : (A.test m n k).S) :
    Access K E u (A.hitPoint b z) ↔
      (A.test m n k).side E.H E.d z.val (ConeTest.sweepAxis b) u := by
  unfold ScaleArray.hitPoint
  rw [access_curve]
  cases b <;> symm <;> apply mem_closure_iff_frequently

end
end Tame.Ray.Box

end
