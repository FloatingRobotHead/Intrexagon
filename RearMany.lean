module

public import PhysicalKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

namespace Rear

def readGap (i : Bool) (d : Data) : ℝ :=
  if i then d.2.2.2.2 else d.2.2.1.2

theorem readGap_cont (i : Bool) : Continuous (readGap i) := by
  cases i
  · exact continuous_snd.snd.fst.snd
  · exact continuous_snd.snd.snd.snd

theorem readGap_key (i : Bool) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :
    readGap i (key K hw hs x) = growth K hw hs x i := by
  cases i <;> rfl

end Rear

end
end Tame.Ray.Box

end
