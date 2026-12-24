module

public import Intrexagon.FilterFinish

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem ShortFrame.right_flat (q : ShortFrame J K p m L a l t r R)
    (side : UniformSide J K p s (Icc L R)) (mi : i ∈ Ioo l r) (mj : j ∈ Ioc r R)
    (b : Bond J K p j i) (y : ordinate J K p i = 0) : Flat (level J K p 0) j := by
  have z : BPair J K.back (-p) m (backwards r) (backwards a) :=
    ⟨sub_lt_sub_left (q.al.trans_lt q.frame.gap) _,q.active⟩
  exact unturn_flat (z.uniform_flat q.tgt.back q.sur.back
    ⟨sub_le_sub_left mj.2 _,sub_lt_sub_left mj.1 _⟩
    ⟨sub_lt_sub_left mi.2 _,sub_lt_sub_left (q.al.trans_lt mi.1) _⟩
    (sub_le_sub_left q.la _) (side.turn.restrict (sub_le_sub_left mj.2 _)
      (sub_le_sub_left q.la _)) b.back ((back_ordinate _ _ _ _).trans y))

end
end Tame.Level

end
