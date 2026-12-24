module

public import Mathlib.Topology.Order.IntermediateValue
public import Intrexagon.Sight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PlaneSplit
open Filter Topology Set Sight
noncomputable section

def Directed (K : Knot) (o : ℝ) (n : Space) : Prop :=
  ∃ᶠ z : ℝ × ℝ in 𝓝 (o,o), z.1 < z.2 ∧
    ∃ δ : ℝ, 0 < δ ∧ K.curve z.2 - K.curve z.1 = δ • n

end
end Tame.PlaneSplit

end
