module

public import Intrexagon.RecurrentCuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def EndFree (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∀ i ∈ Ico L t, ¬ StraddleF J K p m i t

def UpperCuts (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ᶠ l in 𝓝[<] t, l ∈ Ioo L t ∧ ∃ d ∈ Ioc l t, TerminalB J K p m (Icc L t) l d

def SharedLeft (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ioo L t, Shares (signal J K p) t i

variable {J : Camera} {K : Knot} {p L t R i j l d : ℝ} {m : Mode}

theorem OrderedSides.endFree_right (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) : EndFree J K.back (-p) m (backwards R) (backwards t) := by
  intro i m u
  have j := reverse_ico m
  unfold StraddleF at u
  rw [back_twice,neg_neg,back_back] at u
  exact (h.exclude_right v j.1).self_of_nhds ⟨le_rfl,h.tr.le⟩ _ ⟨le_rfl,j.2⟩ u

theorem OrderedSides.shared_right (h : OrderedSides J K p m L t R) :
    SharedLeft J K.back (-p) (backwards R) (backwards t) := by
  intro i m
  have j := reverse_ico (Ioo_subset_Ico_self m)
  simpa only [back_back] using (h.share _ ⟨h.lt.le.trans j.1.le,j.2⟩).back

theorem TerminalB.close (s : TerminalB J K p m (Ico L t) l d) (h : EndFree J K p m L t) :
    TerminalB J K p m (Icc L t) l d := by
  refine ⟨s.toBPair,?_⟩
  intro i mi j mj z
  have it := z.lt.trans_le mj.2
  rcases mj.2.eq_or_lt with rfl|jt
  · exact (h _ ⟨mi.1,it⟩ z.active).elim
  exact s.stop _ ⟨mi.1,it⟩ _ ⟨mj.1,jt⟩ z

theorem OpenUpper.close (h : OpenUpper J K p m L t) (e : EndFree J K p m L t) :
    UpperCuts J K p m L t := by
  unfold OpenUpper at h
  apply h.mono
  rintro l ⟨ml,d,md,s⟩
  exact ⟨ml,d,⟨md.1,md.2.le⟩,s.close e⟩

theorem RegularLevels.end_block (g : RegularLevels J K p (𝓝[<] t)) (it : i < t)
    (m : Mode) : ¬ Earlier J K p m t i := by
  intro e
  obtain ⟨x,h,n⟩ := variable_interval g it (ordinate J K p t)
  exact n ((BlockLE.const e it).2 _ (Ioo_subset_Icc_self h))

theorem EndFree.terminal (h : EndFree J K p m L t) (reg : RegularLevels J K p (𝓝[<] t))
    (b : BPair J K p m l t) : TerminalB J K p m (Icc L t) l t := by
  refine ⟨b,?_⟩
  intro i mi j mj f w
  rcases mj.2.eq_or_lt with rfl|jt
  · exact h i ⟨mi.1,f.lt⟩ f.active
  exact reg.end_block jt m w.more

theorem SharedLeft.upper (h : SharedLeft J K p L t) (v : Chosen J K p t)
    (reg : RegularLevels J K p (𝓝[<] t)) (ml : l ∈ Ioo L t)
    (y : Higher J K p (planeSites J K p t).1 (planeSites J K p t).2 l) (m : Mode) :
    BPair J K p m l t := by
  obtain ⟨z,k,w⟩ := y
  exact ⟨ml.2,Or.inl ⟨_,_,_,w,v.mark,k,
    share_active (fun _ u => h _ ⟨ml.1.trans u.1,u.2⟩) (reg.gap_left ml.2)⟩⟩

theorem EndFree.cuts (e : EndFree J K p m L t) (v : Chosen J K p t)
    (reg : RegularLevels J K p (𝓝[<] t)) (lt : L < t) (h : SharedLeft J K p L t)
    (y : UpperFrom J K p t (𝓝[<] t)) : UpperCuts J K p m L t := by
  unfold UpperFrom at y
  apply (y.and_eventually (show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo L t from Ioo_mem_nhdsLT lt)).mono
  rintro l ⟨u,ml⟩
  exact ⟨ml,t,⟨ml.2,le_rfl⟩,e.terminal reg (h.upper v reg ml u m)⟩

end
end Tame.Level

end
