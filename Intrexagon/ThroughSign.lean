module

public import Intrexagon.FinalAcross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def ThroughSign (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ)
    (L b d R : ℝ) (s : Bool) :=
  ∀ a ∈ D, ∀ c ∈ D, L ≤ a → a < b → b < c → c ≤ R →
    Earlier J K p m c d → ordinate J K p c = ordinate J K p b →
    Bond J K p a c → ¬ Access J K p (ordinate J K p b) s a c

variable {a b c d p t k L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ} {s : Bool}
  {g : ℝ → ℝ}

theorem FinalSign.of_left (e : Left (orients s (level J K p k)) d) (bd : b < d) :
    FinalSign J K p k s b d := by
  have g (u) (h : backwards d < u) :
      ∃ v ∈ Ioo (backwards d) u, 0 < orients s (level J K.back (-p) k) v := by
    obtain ⟨x,⟨l,r⟩,pos⟩ := e (backwards u) (sub_lt_comm.mp h)
    refine ⟨backwards x,⟨back_order r,sub_lt_comm.mp l⟩,?_⟩
    cases s <;> simpa [orients,level,back_signal] using pos
  obtain ⟨v,m,h⟩ := g _ (sub_lt_sub_left bd _)
  exact ⟨⟨v,m,h.ne'⟩,fun _ u _ => g _ u.1⟩

theorem TerminalB.through_full (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b)) (full : CompletePair J K p m d b)
    (endS : FinalSign J K p (ordinate J K p b) s b d) :
    ThroughSign J K p m D L b d R s := by
  intro a ma c mc la ab bc cr through same f
  rcases lt_or_ge c d with cd|dc
  · have y := (r.interlace la ab bc cd dr f B.active.bond).shared v.reg v.levels.1 same.symm sg
    obtain ⟨x,mx,h⟩ := endS.occurs
    exact fun z => v.absent (y.occurs full z mx h)
  exact B.on_last r (la.trans ab.le) dr ma mc ab.le dc cr through sg.1 endS f

theorem complete_by_dual (sg : Signed m (ordinate J K p c))
    (f : Access J K p (ordinate J K p c) s a c)
    (g : Plus (orients s (level J K p (ordinate J K p c))) c) :
    CompletePair J K p m a c := by
  right
  refine ⟨sg,?_⟩
  cases s with
  | true => exact ⟨f,Or.inr ((minus_neg _ _).mpr g)⟩
  | false => exact ⟨Or.inr ((plus_neg _ _).mp g),f⟩

theorem TerminalB.through_initial (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (init : Initial (orients s (level J K p (ordinate J K p b))) b d)
    (has : Access J K p (ordinate J K p b) s d b)
    (tail : FinalSign J K p (ordinate J K p b) s b d ∨
      Flat (level J K p (ordinate J K p b)) b) :
    ThroughSign J K p m D L b d R s := by
  intro a ma c mc la ab bc cr through same f
  rcases lt_or_ge c d with cd|dc
  · have y := (r.interlace la ab bc cd dr f B.active.bond).shared v.reg v.levels.1 same.symm sg
    exact fun z => v.absent (y.initial init has z)
  have lb := la.trans ab.le
  have end_test := fun fin => B.on_last (s := s) r lb dr ma mc ab.le dc cr through sg.1 fin f
  rcases tail with fin|flat
  · exact end_test fin
  let g := orients s (level J K p (ordinate J K p b))
  have k : Flat g b := by cases s; exact flat.neg; exact flat
  have pos : Plus g d := Or.resolve_right has (flat_iff.mp k).2
  rcases dc.eq_or_lt with e|dc
  · subst c
    intro z
    apply B.deficient r v ma mc la ab bc cr dr f
    have y := B.active.bond.on
    rw [← y] at z
    have x : Plus (orients s (level J K p (ordinate J K p d))) d := by rw [y]; exact pos
    exact complete_by_dual (by rw [y]; exact sg.1) z x
  have live := r.walk (lb.trans B.lt.le) cr
  have z : g d = 0 := (orients_zero _ _ _).mpr (B.active.bond.low.level_iff.mpr B.active.bond.on)
  apply end_test
  apply FinalSign.of_left _ B.lt
  apply (Plus.sides pos z).resolve_right
  intro h
  obtain ⟨u,m,e⟩ := h _ dc
  have y := ((BlockLE.const through dc).2 _ (Ioo_subset_Icc_self m)).trans same
  exact e.ne' ((orients_zero _ _ _).mpr ((live _ (Ioo_subset_Icc_self m)).level_iff.mpr y))

end
end Tame.Level

end
