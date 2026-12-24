module

public import ManyHits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set
noncomputable section

abbrev PathCube (τ : ℝ) := Base τ × (Option Bool → Time)
def dropTime {τ : ℝ} (z : PathCube τ) : FrameBase τ :=
  (z.1,fun i => z.2 (some i))
def pathTime {τ : ℝ} (z : PathCube τ) : Time := z.2 none

end
end Tame.Ray.Box

end
