module

public import Intrexagon.EndExclusion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def PairsLeft (D : ℝ → ℝ → Prop) (t : ℝ) : Prop :=
  ∀ a < t, ∃ i ∈ Ioo a t, ∃ j ∈ Ioo i t, D i j

def PairsRight (D : ℝ → ℝ → Prop) (t : ℝ) : Prop :=
  ∀ a > t, ∃ j ∈ Ioo t a, ∃ i ∈ Ioo t j, D i j

variable {J : Camera} {K : Knot} {p t L R a b c i j : ℝ} {m : Mode}

theorem Bond.apart (s : Bond J K p j i) (ij : i ≤ j) : i < j :=
  ij.lt_of_ne (by rintro rfl; exact s.lt.false)

theorem OrderedSides.clear_left (s : OrderedSides J K p m L t R) (v : Chosen J K p t)
    (no : ¬ PairsLeft (StraddleB J K p m) t) :
    ∀ᶠ b in 𝓝[<] t, b ∈ Ioo L t ∧
      ∀ i ∈ Icc L b, ∀ j ∈ Icc b t, ¬ StraddleB J K p m i j := by
  unfold PairsLeft at no
  push Not at no
  obtain ⟨a,at',never⟩ := no
  obtain ⟨u,ut,avoid⟩ := s.noHigher.exterior s.toTarget v at'
  filter_upwards [Ioo_mem_nhdsLT s.lt, Ioo_mem_nhdsLT ut] with b mb ub
  refine ⟨mb,?_⟩
  intro i mi j mj d
  have it := mi.2.trans_lt mb.2
  have ai : a < i := not_le.mp fun e =>
    avoid j ⟨ub.1.trans_le mj.1,mj.2⟩ i ⟨mi.1,e⟩ d.bond
  rcases mj.2.eq_or_lt with rfl|jt
  · exact s.noHigher _ ⟨mi.1,it⟩ d.bond
  exact never i ⟨ai,it⟩ j ⟨d.bond.apart (mi.2.trans mj.1),jt⟩ d

theorem OrderedSides.clear_right (s : OrderedSides J K p m L t R) (v : Chosen J K p t)
    (no : ¬ PairsRight (StraddleB J K p m) t) :
    ∀ᶠ b in 𝓝[>] t, b ∈ Ioo t R ∧
      ∀ i ∈ Icc t b, ∀ j ∈ Icc b R, ¬ StraddleB J K p m i j := by
  unfold PairsRight at no
  push Not at no
  obtain ⟨a,ta,never⟩ := no
  obtain ⟨u,w,⟨ut,tw⟩,avoid⟩ := mem_nhds_iff_exists_Ioo_subset.mp (s.exclude_right v ta)
  filter_upwards [Ioo_mem_nhdsGT s.tr, Ioo_mem_nhdsGT tw] with b mb bw
  refine ⟨mb,?_⟩
  intro i mi j mj d
  have tj := mb.1.trans_le mj.1
  have ja : j < a := not_le.mp fun x =>
    avoid (show i ∈ Ioo u w from ⟨ut.trans_le mi.1,mi.2.trans_lt bw.2⟩)
      ⟨mi.1,mi.2.trans mb.2.le⟩ _ ⟨x,mj.2⟩ d
  rcases mi.1.eq_or_lt with rfl|ti
  · exact (s.exclude_right v tj).self_of_nhds ⟨le_rfl,s.tr.le⟩ _ ⟨le_rfl,mj.2⟩ d
  exact never j ⟨tj,ja⟩ i ⟨ti,d.bond.apart (mi.2.trans mj.1)⟩ d

end
end Tame.Level

end
