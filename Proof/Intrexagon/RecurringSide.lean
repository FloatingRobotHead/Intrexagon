module

public import Intrexagon.DoubleChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Recurs (g : ℝ → ℝ) (L t R : ℝ) :=
  (∀ i ∈ Ico L t, Plus g i → Left g t) ∧ (∀ i ∈ Ioc t R, Plus g i → Right g t)

variable {J : Camera} {K : Knot} {p L l t r R : ℝ} {g : ℝ → ℝ}

theorem left_near (g : ℝ → ℝ) (t : ℝ) :
    ∀ᶠ i in 𝓝[<] t, Plus g i → Left g t := by
  by_cases h : Left g t
  · exact Eventually.of_forall fun _ _ => h
  unfold Left at h
  push Not at h
  obtain ⟨u,ut,n⟩ := h
  filter_upwards [Ioo_mem_nhdsLT ut] with x m f
  obtain ⟨i,mi,v⟩ := frequently_iff.mp f (isOpen_Ioo.mem_nhds m)
  exact (v.not_ge (n i mi)).elim

theorem right_near (g : ℝ → ℝ) (t : ℝ) :
    ∀ᶠ i in 𝓝[>] t, Plus g i → Right g t := by
  by_cases h : Right g t
  · exact Eventually.of_forall fun _ _ => h
  unfold Right at h
  push Not at h
  obtain ⟨u,tu,n⟩ := h
  filter_upwards [Ioo_mem_nhdsGT tu] with x m f
  obtain ⟨i,mi,v⟩ := frequently_iff.mp f (isOpen_Ioo.mem_nhds m)
  exact (v.not_ge (n i mi)).elim

theorem Recurs.shrink (v : Recurs g L t R) (ll : L ≤ l) (rr : r ≤ R) :
    Recurs g l t r :=
  ⟨fun i mi => v.1 i ⟨ll.trans mi.1,mi.2⟩,fun i mi => v.2 i ⟨mi.1,mi.2.trans rr⟩⟩

theorem Recurs.back (v : Recurs (signal J K p) L t R) :
    Recurs (signal J K.back (-p)) (backwards R) (backwards t) (backwards L) := by
  constructor
  · intro i mi u
    exact back_right (v.2 _ (reverse_ico mi) (by simpa only [back_twice,neg_neg] using back_plus u))
  intro i mi u
  exact back_left (v.1 _ (reverse_ioc mi) (by simpa only [back_twice,neg_neg] using back_plus u))

theorem Recurs.back_neg (v : Recurs (-signal J K p) L t R) :
    Recurs (-signal J K.back (-p)) (backwards R) (backwards t) (backwards L) := by
  rw [← opposite_signal] at v ⊢
  exact v.back

end
end Tame.Level

end
