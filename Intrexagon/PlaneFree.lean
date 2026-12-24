module

public import Intrexagon.FreeSelection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

structure OrdinaryCut (J : Camera) (K : Knot) (p a b c : ℝ) : Prop where
  ab : a < b
  bc : b < c
  away : ordinate J K p b ≠ 0
  skips : Skips J K p b
  miss : ∀ i ∈ Icc a b, ∀ j ∈ Icc b c, ¬ StraddleB J K p .plane i j

variable {J : Camera} {K : Knot} {p L t R i j a : ℝ}

theorem OrdinaryCut.weak (h : OrdinaryCut J K p L a R)
    (mi : i ∈ Icc L a) (mj : j ∈ Icc a R) (b : Bond J K p j i)
    (z : ordinate J K p i ≠ 0) : ¬ OrdinaryFull J K p j i :=
  fun f => h.miss _ mi _ mj (b.ordinary z f)

theorem OrderedSides.ordinary_left (s : OrderedSides J K p .plane L t R)
    (v : Chosen J K p t) (reg : RegularLevels J K p (𝓝[<] t))
    (no : ¬ PairsLeft (StraddleB J K p .plane) t) :
    ∃ᶠ l in 𝓝[<] t, OrdinaryCut J K p L l t := by
  have freq : ∃ᶠ l in 𝓝[<] t, ordinate J K p l ≠ 0 ∧ Skips J K p l := by
    apply (nhdsLT_basis t).frequently_iff.mpr
    intro w wt
    obtain ⟨l,ml,h⟩ := s.skip (le_max_left _ _) s.tr.le
      ((nhdsLT_basis t).frequently_iff.mp reg (max L w) (max_lt s.lt wt))
    exact ⟨l,⟨(le_max_right _ _).trans_lt ml.1,ml.2⟩,h⟩
  exact (freq.and_eventually (s.clear_left v no)).mono fun _ h =>
    ⟨h.2.1.1,h.2.1.2,h.1.1,h.1.2,h.2.2⟩

theorem OrderedSides.ordinary_right (s : OrderedSides J K p .plane L t R)
    (v : Chosen J K p t) (reg : RegularLevels J K p (𝓝[>] t))
    (no : ¬ PairsRight (StraddleB J K p .plane) t) :
    ∃ᶠ l in 𝓝[>] t, OrdinaryCut J K p t l R := by
  have freq : ∃ᶠ l in 𝓝[>] t, ordinate J K p l ≠ 0 ∧ Skips J K p l := by
    apply (nhdsGT_basis t).frequently_iff.mpr
    intro w wt
    obtain ⟨l,ml,h⟩ := s.skip s.lt.le (min_le_left _ _)
      ((nhdsGT_basis t).frequently_iff.mp reg (min R w) (lt_min s.tr wt))
    exact ⟨l,⟨ml.1,ml.2.trans_le (min_le_right _ _)⟩,h⟩
  exact (freq.and_eventually (s.clear_right v no)).mono fun _ h =>
    ⟨h.2.1.1,h.2.1.2,h.1.1,h.1.2,h.2.2⟩

end
end Tame.Level

end
