module

public import Intrexagon.NoAcross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

variable {J : Camera} {K : Knot} {p L t R i : ℝ} {m : Mode}

theorem Across.back_B (h : Across t (StraddleB J K p m)) :
    Across (backwards t) (StraddleF J K.back (-p) m) := by
  apply Across.reverse
  exact h.mono fun _ _ q => q.back

theorem LowFlat.back (h : LowFlat J K p t i) :
    LowFlat J K.back (-p) (backwards t) (backwards i) := by
  intro e
  simp only [proj,alt,back_ray] at e ⊢
  obtain ⟨lt,f,n⟩ := h e
  refine ⟨lt,f.back,?_⟩
  intro b
  obtain ⟨z,a,c⟩ := b
  rw [back_signal] at z
  exact n ⟨z,by simpa only [back_twice,neg_neg,back_back] using back_plus a,
    by simpa only [back_twice,neg_neg,back_back] using back_minus c⟩

theorem Secluded.back (s : Secluded J K p L t R) :
    Secluded J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  refine ⟨s.toClearArc.back,?_,?_,?_⟩
  · intro i mi
    have h := s.rightFlat (backwards i) (reverse_ico mi)
    simpa only [back_back] using h.back
  · intro i mi
    have h := s.leftFlat (backwards i) (reverse_ioc mi)
    simpa only [back_back] using h.back
  intro i mi
  have h := s.share (backwards i) (reverse_icc mi)
  simpa only [back_back] using h.back

theorem proj_backwards (J : Camera) (K : Knot) (p i : ℝ) :
    proj J K.back (-p) (backwards i) = proj J K p i := by simp only [proj,alt,back_ray]

theorem reverse_proj (J : Camera) (K : Knot) (p i : ℝ) :
    proj J K.back (-p) i = proj J K p (backwards i) := by simp only [proj,alt,reverse_ray]

theorem split_back (s : Split J K p) : Split J K.back (-p) := by
  intro a b ab ba ha hb e
  have A : ((-1-a : ℚ) : ℝ) = backwards a := by simp [backwards]
  have B : ((-1-b : ℚ) : ℝ) = backwards b := by simp [backwards]
  apply s (-1-b) (-1-a) (by rw [A,B]; exact back_order ab)
    (by rwa [A,B,back_span])
  · rw [B]; rwa [front,reverse_ray] at hb
  · rw [A]; rwa [front,reverse_ray] at ha
  rw [A,B]
  simp only [reverse_proj] at e
  exact e.symm

end
end Tame.Level

end
