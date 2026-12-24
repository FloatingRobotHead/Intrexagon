module

public import LevelSelection
public import FixedBase
public import TestContinuum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {lo hi : ℝ}

abbrev PairLevel := Bool → ℝ
def levelsIn (lo hi : ℝ) : Set PairLevel := {q | ∀ i, q i ∈ Icc lo hi}

end
end Tame.Ray.Box

end
