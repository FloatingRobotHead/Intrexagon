module

public import Intrexagon.LastLeft

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i k x z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {α : Bool} {duty : ℝ → Option Bool}
variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.empty_level (sg : Signed m k)
    (z : ¬ ∃ i ∈ Ioo l r, ordinate J K p i = k) :
    MiddleLevel J K p m L l r R k := by
  apply q.ranks.entire sg
  exact fun _ _ => ⟨fun _ => none,fun i a _ _ _ e => (z ⟨i,a,e⟩).elim⟩

theorem NearShort.off_right (d : Distinguished J K p m k) (u : Nonquiet J K p t k)
    (off : ordinate J K p r ≠ k) : MiddleLevel J K p m L l r R k := by
  by_cases hit : ∃ i ∈ Ioo l r, ordinate J K p i = k
  case neg => exact q.empty_level d.1 hit
  obtain ⟨i,mi,h⟩ := hit
  obtain ⟨s,_,v⟩ := q.right_free mi h d off
  obtain ⟨α,g⟩ := q.guide d
  obtain ⟨duty,late⟩ := q.late_guide d.1
  intro M w V c n δ pos
  obtain ⟨N,a,z,_⟩ := q.right_first d.1 w (s := s) v c n (half_pos pos)
  have t0 := half_pos (half_pos pos)
  obtain ⟨B,b,x⟩ := (z.late q off u late).move z.ranks d.1 c n t0
  obtain ⟨H,r⟩ := (z.final q off u late g b x).done q g d.1 c n t0
  exact ⟨N.trans (B.trans H),a.then_finish (x.then_finish r)⟩

theorem NearShort.except_right
    (h : Distinguished J K p m (ordinate J K p r) → Nonquiet J K p t (ordinate J K p r) →
      MiddleLevel J K p m L l r R (ordinate J K p r)) :
    SignedMiddle J K p m L l r R := by
  apply q.by_listed
  intro k _ d u
  by_cases off : ordinate J K p r = k
  · subst k
    exact h d u
  exact q.off_right d u off

end
end Tame.Level

end
