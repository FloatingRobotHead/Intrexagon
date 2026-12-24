module

public import LateRecords
public import RecordRecovery

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Split ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P} {rev : Bool}

theorem ScaleArray.projectFive_one (A : ScaleArray K L) (z : (A.test m n k).S)
    (rev : Bool) (i j : Fin 6) :
    A.projectFive z rev i j 1 = A.clock6 z (if rev then 5 else 2) := by
  cases rev <;> simp [projectFive,fiveTimes,fiveIdx,fiveProjection]

end
end Tame.Ray.Box

end
