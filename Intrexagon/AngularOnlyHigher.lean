module

public import Intrexagon.GroundRight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b c i x y z s L R : ℝ} {D E : Set ℝ} {C : Set Pt}
open Graph Level
open Turn Stack Flow
variable {f : ℝ → Strip}

theorem Scene.only_higher (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (up : Higher J K t p) :
    View.BoxAt K t := by
  have backward (x : ¬ FullLeft J K t p) : Across t (StraddleB J K p .plane) :=
    by_contra fun z => s.fail (s.quiet_left up x z s.right_rule)
  have forward (y : ¬ FullRight J K t p) : Across t (StraddleF J K p .plane) := by
    by_contra z
    exact b.fail (b.quiet_left up.back
      (fun n => y (by simpa only [back_twice,neg_neg,back_back] using n.back))
      (fun e => z (by simpa only [back_twice,neg_neg,back_back] using e.back_B)) b.right_rule)
  by_cases x : FullLeft J K t p
  · exact s.both_full b up x (by_contra fun y => s.fail (s.opposed up x (forward y)))
  have z := backward x
  have y : ¬ FullRight J K t p := fun r => b.fail (b.opposed up.back r.back z.back_B)
  obtain ⟨L,R,h,c⟩ := s.higher_arc up (inter_mem (left_neighborhood x) (right_neighborhood y))
  have q := h.quiet (r:=R) (fun i m => (le_total i t).elim (c m).1 (c m).2) le_rfl
  exact h.both s.dust s.rev q z (forward y)

end
end Tame.Angle

end
