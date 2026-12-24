module

public import Intrexagon.LateBlocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def LowerCuts (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ᶠ l in 𝓝[<] t, l ∈ Ioo L t ∧ ∃ a ∈ Ico L l, TerminalF J K p m (Icc L t) a l

def EarlyForward (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ u < t, ∃ᶠ l in 𝓝[<] t, ∃ a ∈ Icc L u, FPair J K p m a l

variable {J : Camera} {K : Knot} {p L t R a b c d u : ℝ} {m : Mode}

theorem RegularLevels.buffer (g : RegularLevels J K p (𝓝[<] t)) (ut : u < t) (m : Mode) :
    ∃ w < t, ∀ a ≤ u, ∀ b ∈ Icc w t, ¬ Earlier J K p m b a := by
  obtain ⟨w,⟨uw,wt⟩,ne⟩ := variable_interval g ut (ordinate J K p u)
  refine ⟨w,wt,?_⟩
  intro a au b mb h
  have e := (BlockLE.const h (au.trans_lt (uw.trans_le mb.1))).2
  exact ne ((e w ⟨au.trans uw.le,mb.1⟩).trans (e _ ⟨au,uw.le.trans mb.1⟩).symm)

theorem NoHigher.far_terminal (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (g : RegularLevels J K p (𝓝[<] t)) (ut : u < t) (m : Mode) :
    ∀ᶠ l in 𝓝[<] t, ∀ a ∈ Icc L u, FPair J K p m a l → TerminalF J K p m (Icc L t) a l := by
  obtain ⟨w,wt,wall⟩ := g.buffer ut m
  obtain ⟨b,bt,avoid⟩ := h.exterior r v wt
  filter_upwards [Ioo_mem_nhdsLT bt] with l ml a ma f
  refine ⟨f,?_⟩
  intro i mi j mj d replace
  obtain ⟨early,late⟩ := replace.other
  have iw := not_le.mp (fun e => wall _ ma.2 i ⟨e,mi.2⟩ early)
  exact avoid j ⟨ml.1.trans_le late,mj.2⟩ i ⟨mi.1,iw.le⟩ d.active.bond

theorem EarlyForward.ready (a : EarlyForward J K p m L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (g : RegularLevels J K p (𝓝[<] t)) (h : NoHigher J K p L t) :
    LowerCuts J K p m L t := by
  obtain ⟨u,ut,d⟩ := a
  apply (d.and_eventually ((h.far_terminal r v g ut m).and
    (show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo L t from Ioo_mem_nhdsLT r.lt))).mono
  rintro i ⟨⟨x,m,f⟩,stop,w⟩
  exact ⟨w,x,⟨m.1,f.lt⟩,stop _ m f⟩

theorem TerminalF.close (s : TerminalF J K p m (Ico L t) a c) (h : NoHigher J K p L t) :
    TerminalF J K p m (Icc L t) a c := by
  refine ⟨s.pair,?_⟩
  intro b mb d md z
  have bt := z.lt.trans_le md.2
  rcases md.2.eq_or_lt with rfl|dt
  · exact (h _ ⟨mb.1,bt⟩ z.active.bond).elim
  exact s.stop _ ⟨mb.1,bt⟩ _ ⟨md.1,dt⟩ z

end
end Tame.Level

end
