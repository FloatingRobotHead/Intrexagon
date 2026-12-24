module

public import Intrexagon.LivePartner

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Recurrent (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (t : ℝ) :=
  ∀ u < t, ∃ i ∈ Ioo u t, ∃ j ∈ Ioo i t, BPair J K p m i j ∨ FPair J K p m i j

def OpenUpper (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ᶠ l in 𝓝[<] t, l ∈ Ioo L t ∧ ∃ d ∈ Ioo l t, TerminalB J K p m (Ico L t) l d

def DepthChoice (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  LevelChoices J K p m ∧ LevelChoices J K.back (-p) m

variable {J : Camera} {K : Knot} {p L t R i j a : ℝ} {m : Mode}

theorem DepthChoice.back (h : DepthChoice J K p m) : DepthChoice J K.back (-p) m :=
  ⟨h.2,by rw [back_twice,neg_neg]; exact h.1⟩

theorem PairsLeft.deep (h : PairsLeft (StraddleB J K p m) t) : Recurrent J K p m t := by
  intro u ut
  obtain ⟨i,mi,j,mj,b⟩ := h u ut
  exact ⟨i,mi,j,mj,Or.inl ⟨mj.1,b⟩⟩

theorem PairsRight.deep (h : PairsRight (StraddleB J K p m) t) :
    Recurrent J K.back (-p) m (backwards t) := by
  intro u ut
  have tu : t < backwards u := lt_sub_comm.mp ut
  obtain ⟨j,⟨tj,ju⟩,i,⟨ti,ij⟩,b⟩ := h _ tu
  have uj : u < backwards j := lt_sub_comm.mp ju
  have d : BPair J K p m i j := ⟨ij,b⟩
  exact ⟨_,⟨uj,sub_lt_sub_left tj _⟩,_,⟨sub_lt_sub_left ij _,sub_lt_sub_left ti _⟩,Or.inr d.reverse⟩

theorem Recurrent.expand (h : Recurrent J K p m t) (r : Target J K p L t R)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (reg : RegularLevels J K p (𝓝[<] t)) {u : ℝ} (ut : u < t) :
    ∃ i ∈ Ico L t, ∃ j ∈ Ioo (max L u) t,
      TerminalB J K p m (Ico L t) i j ∨ TerminalF J K p m (Ico L t) i j := by
  obtain ⟨b,⟨mb,bt⟩,late⟩ := reg.shorten (max_lt r.lt ut) m
  obtain ⟨x,⟨bx,xt⟩,y,⟨xy,yt⟩,w⟩ := h _ bt
  have lx := (le_max_left L u).trans (mb.trans bx).le
  obtain ⟨i,mi,j,mj,e,z⟩ := terminate (fun s => s.impossible r v.faithful dc.1 dc.2 no)
    (show Ico L t ⊆ Icc L R from Ico_subset_Icc_self.trans (Icc_subset_Icc_right r.tr.le))
    ⟨lx,xt⟩ ⟨lx.trans xy.le,yt⟩ w
  exact ⟨i,mi,j,⟨late _ ⟨bx.trans xy,yt⟩ _ e.2,mj.2⟩,z⟩

theorem Recurrent.cuts (h : Recurrent J K p m t) (r : Target J K p L t R)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (reg : RegularLevels J K p (𝓝[<] t)) (low : NoHigher J K p L t) :
    OpenUpper J K p m L t ∨ LowerCuts J K p m L t := by
  unfold OpenUpper LowerCuts
  rw [← frequently_or_distrib]
  apply frequently_iff.mpr
  intro S hS
  obtain ⟨a,at',w⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hS
  have mt := max_lt r.lt (show a < t from at')
  obtain ⟨u,ut,avoid⟩ := low.exterior r v mt
  obtain ⟨i,mi,j,⟨mj,jt⟩,b|f⟩ := h.expand r v dc no reg (max_lt mt ut)
  · have uj := (le_max_right _ _).trans_lt mj
    have k := (max_lt_iff.mp uj).2
    have q : max L a < i := not_le.mp (fun e => avoid j ⟨k,jt.le⟩ i ⟨mi.1,e⟩ b.active.bond)
    obtain ⟨li,ai⟩ := max_lt_iff.mp q
    exact ⟨i,w ⟨ai,mi.2⟩,Or.inl ⟨⟨li,mi.2⟩,j,⟨b.lt,jt⟩,b⟩⟩
  have q := (max_lt_iff.mp (max_lt_iff.mp mj).2).1
  obtain ⟨lj,aj⟩ := max_lt_iff.mp q
  exact ⟨j,w ⟨aj,jt⟩,Or.inr ⟨⟨lj,jt⟩,i,⟨mi.1,f.pair.lt⟩,f.close low⟩⟩

end
end Tame.Level

end
