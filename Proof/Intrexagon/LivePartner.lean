module

public import Intrexagon.FlatPartner

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def LiveLower (J : Camera) (K : Knot) (p t : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, Bond J K p i t ∧ ¬ Flat (signal J K p) i

variable {J : Camera} {K : Knot} {p L t R i j a l : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem common_full {s : Bool} (u : Plus (orients s g) i) (v : Plus (orients s g) j) :
    Full g i j := by
  cases s with
  | true => exact full_of_plus u v
  | false =>
    have h : Full (-g) i j := full_of_plus u v
    simpa only [neg_neg] using h.neg

theorem LiveLower.frequent (h : LiveLower J K p t) :
    ∃ s, ∃ᶠ i in 𝓝[<] t, Bond J K p i t ∧ Plus (orients s (signal J K p)) i := by
  unfold LiveLower at h
  simp only [flat_iff,not_and_or,not_not,and_or_left,frequently_or_distrib] at h
  rcases h with u|v
  · exact ⟨true,u⟩
  exact ⟨false,by simpa [orients] using v⟩

theorem full_forward (d : Bond J K p a l) (z : ordinate J K p a = 0)
    (f : Full (signal J K p) a l) (gap : NonflatGap (signal J K p) a l) (m : Mode) :
    FPair J K p m a l := by
  have rev : Full (signal J K.back (-p)) (backwards a) (backwards l) := by
    refine ⟨f.1.imp back_plus back_minus,?_⟩
    have h := f.2
    simp only [Far,plus_neg,minus_neg] at h ⊢
    exact h.imp back_minus back_plus
  have eq := d.on.symm.trans z
  have on : ordinate J K.back (-p) (backwards l) = 0 := by rwa [back_ordinate]
  have back := gap.back
  obtain ⟨x,⟨ax,xl⟩,_⟩ := gap
  refine ⟨sub_lt_sub_left (ax.trans xl) _,d.back.act on (Or.inl rfl) ?_⟩
  rw [level_zero]
  exact active_of_full rev back

theorem LiveLower.early (h : LiveLower J K p t) (lt : L < t) (v : Chosen J K p t)
    (reg : RegularLevels J K p (𝓝[<] t)) (m : Mode) : EarlyForward J K p m L t := by
  obtain ⟨s,w⟩ := h.frequent
  obtain ⟨a,⟨la,at'⟩,d,sa⟩ := frequently_iff.mp w (Ioo_mem_nhdsLT lt)
  obtain ⟨x,⟨ax,xt⟩,nz⟩ := reg.gap_left at'
  have z : ordinate J K p a = 0 := by rw [ordinate,d.same,on_proj v.mark]
  have ht : ∀ᶠ i in 𝓝[<] t, alt J K p a < alt J K p i :=
    ((d.high.near tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).2.1.eventually
      (lt_mem_nhds d.lt))
  refine ⟨a,at',?_⟩
  apply (w.and_eventually (ht.and (show ∀ᶠ l in 𝓝[<] t, l ∈ Ioo x t from Ioo_mem_nhdsLT xt))).mono
  rintro l ⟨⟨o,sl⟩,al,xl,_⟩
  have b : Bond J K p a l := ⟨d.low,o.low,d.same.trans o.same.symm,al⟩
  exact ⟨a,⟨la.le,le_rfl⟩,full_forward b z (common_full sa sl) ⟨x,⟨ax,xl⟩,nz⟩ m⟩

theorem NoHigher.cut_live (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (reg : RegularLevels J K p (𝓝[<] t)) (live : LiveLower J K p t)
    (m : Mode) : LowerCuts J K p m L t :=
  (live.early r.lt v reg m).ready r v reg h

end
end Tame.Level

end
