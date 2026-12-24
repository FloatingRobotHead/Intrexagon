module

public import Intrexagon.TerminalPair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p a b c d : ℝ} {m : Mode} {D : Set ℝ} {g : ℝ → ℝ}

theorem initial_flat_tail (h : Initial g b d) (no : ¬ Plus g b) :
    ∀ᶠ i in 𝓝[>] b, g i = 0 := by
  obtain ⟨u,⟨bu,ud⟩,_⟩ := h.1
  obtain ⟨l,r,⟨lb,br⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp (not_frequently.mp no)
  have bound := lt_min br (bu.trans ud)
  filter_upwards [Ioo_mem_nhdsGT bound] with i mi
  by_contra nz
  obtain ⟨x,⟨bx,xr⟩,pos⟩ := h.2 _ ⟨bound,min_le_right _ _⟩ ⟨i,mi,nz⟩
  exact w ⟨lb.trans bx,xr.trans_le (min_le_left _ _)⟩ pos

theorem initial_single (h : Initial g b d) (nf : ¬ Flat g b) (no : ¬ Far (-g) d b) :
    Minus g b ∧ ∀ᶠ i in 𝓝[>] b, g i = 0 := by
  have miss : ¬ Plus g b := fun u => no (Or.inr ((minus_neg _ _).mpr u))
  exact ⟨by_contra fun z => nf (flat_iff.mpr ⟨miss,z⟩),initial_flat_tail h miss⟩

theorem Active.nonfull (h : Active g b d) (nf : ¬ Flat g b) (no : ¬ Full g d b) :
    (∃ s, Initial (orients s g) b d ∧ Minus (orients s g) b) ∧
      ∀ᶠ i in 𝓝[>] b, g i = 0 := by
  rcases h with ⟨i,v⟩|⟨i,v⟩
  · obtain ⟨u,w⟩ := initial_single i nf (fun z => no ⟨v,z⟩)
    exact ⟨⟨true,i,u⟩,w⟩
  obtain ⟨u,w⟩ := initial_single i (fun z => nf (by simpa using z.neg))
    (fun z => no ⟨by simpa using z,v⟩)
  exact ⟨⟨false,i,u⟩,by simpa using w⟩

theorem strict_block_start (nf : ¬ Flat g b) (right : ∀ᶠ i in 𝓝[>] b, g i = 0)
    (ab : a < b) : ¬ ∀ i ∈ Icc a b, g i = 0 := by
  intro left
  apply nf
  obtain ⟨u,bu,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp right
  filter_upwards [Ioo_mem_nhds ab bu] with i m
  rcases le_or_gt i b with e|e
  · exact left i ⟨m.1.le,e⟩
  exact h ⟨e,m.2⟩

theorem BPair.extra (h : BPair J K p m b d)
    (ab : a < b) (cd : c < d) (j : Earlier J K p m d c)
    (live : ∀ i ∈ Icc a b, front J K p i)
    (nf : ¬ Flat (level J K p (ordinate J K p b)) b)
    (no : ¬ Full (level J K p (ordinate J K p b)) d b) :
    Outward J K p m b d a c := by
  have sg := (j.distinguished cd).1
  rw [h.active.bond.on] at sg
  obtain ⟨u,w⟩ := (h.active.act rfl sg).nonfull nf no
  refine ⟨ab.le,Or.inr ⟨cd,j,?_,u⟩⟩
  intro e
  exact strict_block_start nf w ab (fun _ m => (live _ m).level_iff.mpr ((BlockLE.const e ab).2 _ m))

theorem TerminalB.containing (h : TerminalB J K p m D b d) (ma : a ∈ D) (mc : c ∈ D)
    (ab : a ≤ b) (dc : d ≤ c) : ¬ StraddleF J K p m a c :=
  fun z => h.stop _ ma _ mc ⟨sub_lt_sub_left (ab.trans_lt (h.lt.trans_le dc)) _,z⟩ ⟨ab,Or.inl dc⟩

theorem TerminalB.extra (h : TerminalB J K p m D b d) (ma : a ∈ D) (mc : c ∈ D)
    (ab : a < b) (bc : b < c) (j : Earlier J K p m d c)
    (live : ∀ i ∈ Icc a b, front J K p i)
    (nf : ¬ Flat (level J K p (ordinate J K p b)) b)
    (no : ¬ Full (level J K p (ordinate J K p b)) d b) : ¬ StraddleF J K p m a c := by
  rcases le_or_gt d c with e|e
  · exact h.containing ma mc ab.le e
  exact fun u => h.stop _ ma _ mc ⟨sub_lt_sub_left (ab.trans bc) _,u⟩
    (h.toBPair.extra ab e j live nf no)

end
end Tame.Level

end
