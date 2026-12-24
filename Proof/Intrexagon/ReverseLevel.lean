module

public import Intrexagon.PeakExclusion
public import Intrexagon.GapSelection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {g : ℝ → ℝ} {i a b p x y s : ℝ} {J : Camera} {K : Knot}

def Left (g : ℝ → ℝ) (i : ℝ) := ∀ a < i, ∃ u ∈ Ioo a i, 0 < g u
def Right (g : ℝ → ℝ) (i : ℝ) := ∀ b > i, ∃ u ∈ Ioo i b, 0 < g u

theorem Plus.sides (h : Placed.Plus g i) (z : g i = 0) : Left g i ∨ Right g i := by
  by_contra! bad
  unfold Left Right at bad
  push Not at bad
  obtain ⟨⟨a,l,hl⟩,⟨b,r,hr⟩⟩ := bad
  obtain ⟨u,⟨au,ub⟩,pos⟩ := frequently_iff.mp h (Ioo_mem_nhds l r)
  rcases lt_trichotomy u i with h|rfl|h
  · exact pos.not_ge (hl _ ⟨au,h⟩)
  · exact pos.ne' z
  · exact pos.not_ge (hr _ ⟨h,ub⟩)

theorem Left.plus (l : Left g i) : Plus g i := by
  apply frequently_iff.mpr
  intro S m
  obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨u,⟨v,w⟩,p⟩ := l _ ai
  exact ⟨u,sub ⟨v,w.trans ib⟩,p⟩

theorem Right.plus (r : Right g i) : Plus g i := by
  apply frequently_iff.mpr
  intro S m
  obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨u,⟨v,w⟩,p⟩ := r _ ib
  exact ⟨u,sub ⟨ai.trans v,w⟩,p⟩

theorem left_osc (l : Left g i) (n : Left (-g) i) : Oscillates g i := by
  left
  intro a ai
  exact ⟨by simpa using n a ai,l a ai⟩

theorem right_osc (l : Right g i) (n : Right (-g) i) : Oscillates g i := by
  right
  intro b ib
  exact ⟨by simpa using n b ib,l b ib⟩

theorem switch_pos : Switch g i 1 ↔ Oscillates g i ∨ Left g i ∧ Right (-g) i := by
  simp [Switch,Left,Right]

theorem switch_neg : Switch g i (-1) ↔ Oscillates g i ∨ Left (-g) i ∧ Right g i := by
  simp [Switch,Left,Right]

theorem both_cases (h : i ∈ bothSet g) :
    (Left g i ∧ Left (-g) i) ∨ (Right g i ∧ Right (-g) i) ∨
    (Left g i ∧ Right (-g) i) ∨ (Left (-g) i ∧ Right g i) := by
  have a := Plus.sides h.2.1 h.1
  have b := Plus.sides ((plus_neg _ _).mpr h.2.2) (by simp [h.1])
  tauto

theorem both_switch (h : i ∈ bothSet g) : Switch g i 1 ∨ Switch g i (-1) := by
  rw [switch_pos,switch_neg]
  rcases both_cases h with ⟨a,b⟩|⟨a,b⟩|c|d
  · exact Or.inl (Or.inl (left_osc a b))
  · exact Or.inl (Or.inl (right_osc a b))
  · exact Or.inl (Or.inr c)
  · exact Or.inr (Or.inr d)

theorem switch_flip (h : Switch g i (-1)) : Switch (-g) i 1 := by
  rw [switch_pos,neg_neg]
  exact (switch_neg.mp h).imp osc_neg id

theorem back_back (t : ℝ) : backwards (backwards t) = t := sub_sub_cancel _ _

theorem reverse_icc (m : i ∈ Icc (backwards b) (backwards a)) : backwards i ∈ Icc a b :=
  ⟨le_sub_comm.mp m.2,sub_le_comm.mp m.1⟩

theorem reverse_ico (m : i ∈ Ico (backwards b) (backwards a)) : backwards i ∈ Ioc a b :=
  ⟨lt_sub_comm.mp m.2,sub_le_comm.mp m.1⟩

theorem reverse_ioc (m : i ∈ Ioc (backwards b) (backwards a)) : backwards i ∈ Ico a b :=
  ⟨le_sub_comm.mp m.2,sub_lt_comm.mp m.1⟩

theorem back_tendsto (i : ℝ) : Tendsto backwards (𝓝 (backwards i)) (𝓝 i) := by
  simpa only [back_back] using back_cont.tendsto (backwards i)

theorem reverse_ray (K : Knot) (p i : ℝ) : ray K.back (-p) i = ray K p (backwards i) := by
  simpa only [back_back] using back_ray K p (backwards i)

theorem back_left (l : Left (signal J K p) i) :
    Right (signal J K.back (-p)) (backwards i) := by
  intro b ib
  obtain ⟨u,⟨x,y⟩,pos⟩ := l (backwards b) (sub_lt_comm.mp ib)
  exact ⟨backwards u,⟨back_order y,sub_lt_comm.mp x⟩,by rwa [back_signal]⟩

theorem back_right (r : Right (signal J K p) i) :
    Left (signal J K.back (-p)) (backwards i) := by
  intro a ai
  obtain ⟨u,⟨x,y⟩,pos⟩ := r (backwards a) (lt_sub_comm.mp ai)
  exact ⟨backwards u,⟨lt_sub_comm.mp y,back_order x⟩,by rwa [back_signal]⟩

theorem back_osc (o : Oscillates (signal J K p) i) :
    Oscillates (signal J K.back (-p)) (backwards i) := by
  rcases o with h|h
  · apply right_osc
    · exact back_left (fun a k => (h a k).2)
    rw [← opposite_signal]
    apply back_left
    rw [opposite_signal]
    exact fun a k => by simpa using (h a k).1
  apply left_osc
  · exact back_right (fun a k => (h a k).2)
  rw [← opposite_signal]
  apply back_right
  rw [opposite_signal]
  exact fun a k => by simpa using (h a k).1

theorem back_switch (h : Switch (signal J K p) i 1) :
    Switch (signal J K.back (-p)) (backwards i) (-1) := by
  rw [switch_neg]
  rcases switch_pos.mp h with o|⟨l,r⟩
  · exact Or.inl (back_osc o)
  right
  refine ⟨?_,back_left l⟩
  rw [← opposite_signal]
  apply back_right
  rwa [opposite_signal]

theorem Moves.back (m : Moves J K p i x y s) :
    Moves J K.back (-p) (backwards i) x y s := by
  intro ε pos
  obtain ⟨v,u,z,a,b,c,d,h⟩ := m ε pos
  refine ⟨v,backwards u,z,a,b,?_,d,back_on h⟩
  simpa only [backwards,dist_sub_left] using c

end
end Tame.Level

end
