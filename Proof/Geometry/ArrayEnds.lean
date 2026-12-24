module

public import Lateral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem left_closed : IsClosed A.I := A.pin.left.isClosed (listed_closed A.pin.listed)
theorem right_closed : IsClosed A.J := A.pin.right.isClosed (listed_closed A.pin.listed)

namespace Cluster
variable {A} {m n : ℕ} {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b)

theorem right_end : K.curve (c.t 3) ∈ A.J := by
  apply A.right_closed.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 3))
  exact Eventually.of_forall fun k => (A.pin.ends _ _ (c.signed k).1).2.2.1

theorem right_tip : K.curve (c.t 4) ∈ A.J := by
  apply A.right_closed.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 4))
  exact Eventually.of_forall fun k => (A.pin.ends _ _ (c.signed k).1).2.2.2

end Cluster
end ScaleArray
end
end Tame.Ray.Box

end
