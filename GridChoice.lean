module

public import GridFrames
public import VertexHalf
public import TwoActive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

def GridControl (K : Knot) (hw : 0 < w) (hs : w < 1/2)
    (T : ℕ → Bool → ℝ) (C : Bool → FrameBase τ → ℝ) : Prop :=
  ∀ n i x, growth K hw hs x i * C i x = T n i →
    GoodRear K hw hs x ∧ (CompletedForward K hw hs x → AtMostOne K (vertices K w x))

end
end Tame.Ray.Box

end
