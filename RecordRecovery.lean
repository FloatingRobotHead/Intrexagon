module

public import LateArm
public import PicEqTail

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b : ℝ}

def projectFive (A : ScaleArray K L) {m n k : ℕ} (z : (A.test m n k).S)
    (rev : Bool) (i j : Fin 6) := fiveTimes (A.clock6 z ∘ fiveProjection i j) rev

end
end Tame.Ray.Box.ScaleArray

end
