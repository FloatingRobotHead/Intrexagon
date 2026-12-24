module

public import Intrexagon.MixedUpper

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b k z r s L R : ℝ} {D E : Set ℝ} {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow

theorem Scene.oriented (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p)
    (l : LowLeft J K t p) (r : FullRight J K t p) : View.BoxAt K t := by
  obtain ⟨L,R,h,_⟩ := s.mixed_arc b m l r univ_mem
  by_cases n : OftenForward J K p L t
  · exact h.box s r (h.lower s (.inl n))
  obtain ⟨L',R',k,q⟩ := h.quiet_arc s b m l r n
  apply k.box s r
  by_cases n' : OftenForward J K p L' t
  · exact k.lower s (.inl n')
  by_cases z : OftenBackward J K p L' t
  · exact k.upper s q z
  exact k.lower s (.inr (k.options n' z))

theorem Scene.mixed (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p) :
    View.BoxAt K t := by
  obtain ⟨l|l,r|r⟩ := s.mixed_types m
  · exact (s.one_left l r).elim
  · exact s.oriented b m l r
  · have g : Scene J K.back.back (backwards (backwards t)) D C (- -p) := by
      simpa only [back_twice,neg_neg,back_back] using s
    apply View.box_back_iff.mp
    exact b.oriented g (fun n => m (by simpa only [back_twice,neg_neg,back_back]
      using n.back)) l.back r.back
  · exact (b.one_left l.back r.back).elim

end
end Tame.Angle

end
