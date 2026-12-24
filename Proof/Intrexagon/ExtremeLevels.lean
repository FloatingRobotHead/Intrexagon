module

public import Intrexagon.DirectionClosure

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

def highs (g : ℝ → ℝ) : Set ℝ := {v | ∃ i, g i = v ∧ ∀ᶠ j in 𝓝 i, g j ≤ v}
def lows (g : ℝ → ℝ) : Set ℝ := {v | ∃ i, g i = v ∧ ∀ᶠ j in 𝓝 i, v ≤ g j}
def extrema (g : ℝ → ℝ) := highs g ∪ lows g

theorem highs_countable (g : ℝ → ℝ) : (highs g).Countable := by
  let S (w : ℚ × ℚ) := {v : ℝ | ∃ i ∈ Ioo (w.1:ℝ) (w.2:ℝ), g i = v ∧
    ∀ j ∈ Ioo (w.1:ℝ) (w.2:ℝ), g j ≤ v}
  have one (w : ℚ × ℚ) : (S w).Subsingleton := by
    rintro v ⟨i,hi,rfl,h⟩ u ⟨j,hj,rfl,k⟩
    exact (k _ hi).antisymm (h _ hj)
  apply (countable_iUnion fun w => (one w).countable).mono
  rintro v ⟨i,rfl,ev⟩
  obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨l,al,li⟩ := exists_rat_btwn ai
  obtain ⟨r,ir,rb⟩ := exists_rat_btwn ib
  exact mem_iUnion.mpr ⟨(l,r),i,⟨li,ir⟩,rfl,fun j m => sub ⟨al.trans m.1,m.2.trans rb⟩⟩

theorem lows_countable (g : ℝ → ℝ) : (lows g).Countable := by
  apply ((highs_countable (-g)).image Neg.neg).mono
  rintro v ⟨i,rfl,e⟩
  exact ⟨-g i,⟨i,rfl,e.mono fun j h => neg_le_neg h⟩,neg_neg _⟩

theorem extrema_countable (g : ℝ → ℝ) : (extrema g).Countable :=
  (highs_countable g).union (lows_countable g)

def ordinate (J : Camera) (K : Knot) (p i : ℝ) := (proj J K p i).2

variable {J : Camera} {K : Knot} {p i j k : ℝ}

theorem near_ordinate (h : Chord.front J K p i) :
    ∀ᶠ u in 𝓝 i, (0 < level J K p k u ↔ k < ordinate J K p u) ∧
      (level J K p k u < 0 ↔ ordinate J K p u < k) := by
  filter_upwards [(h.near tendsto_const_nhds tendsto_id).1] with u hu
  change Chord.front J K p u at hu
  have e := hu.vertical k
  change alt J K p u * level J K p k u = ordinate J K p u - k at e
  constructor
  · conv_rhs => rw [← sub_pos,← e,mul_pos_iff_of_pos_left hu.pos]
  conv_rhs => rw [← sub_neg,← e]
  simpa using (mul_lt_mul_iff_right₀ hu.pos (b := level J K p k u) (c := 0)).symm

theorem near_plus (h : Chord.front J K p i) :
    Plus (level J K p k) i ↔ ∃ᶠ u in 𝓝 i, k < ordinate J K p u :=
  frequently_congr ((near_ordinate h).mono fun _ h => h.1)

theorem near_minus (h : Chord.front J K p i) :
    Minus (level J K p k) i ↔ ∃ᶠ u in 𝓝 i, ordinate J K p u < k :=
  frequently_congr ((near_ordinate h).mono fun _ h => h.2)

theorem nonextreme (h : Chord.front J K p i) (on : ordinate J K p i = k)
    (regular : k ∉ extrema (ordinate J K p)) :
    i ∈ bothSet (level J K p k) := by
  refine ⟨h.level_iff.mpr on,(near_plus h).mpr ?_,(near_minus h).mpr ?_⟩
  · by_contra bad
    exact regular (Or.inl ⟨i,on,(not_frequently.mp bad).mono fun _ x => le_of_not_gt x⟩)
  by_contra bad
  exact regular (Or.inr ⟨i,on,(not_frequently.mp bad).mono fun _ x => le_of_not_gt x⟩)

theorem weak_extreme (l : Lateral J K p) (f : Frozen J K p)
    (hi : Chord.front J K p i) (hj : Chord.front J K p j)
    (same : proj J K p i = proj J K p j) (ne : alt J K p i ≠ alt J K p j)
    (weak : ¬ OrdinaryFull J K p i j) : ordinate J K p j ∈ extrema (ordinate J K p) := by
  by_contra h
  exact weak (l.full f hi hj same ne rfl (full_of_both (nonextreme hj rfl h)))

end
end Tame.Level

end
