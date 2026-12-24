module

public import Intrexagon.EndActivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

structure Target (J : Camera) (K : Knot) (p L t R : ℝ) : Prop where
  lt : L < t
  tr : t < R
  rp : R < p
  pl : p < L+1
  live : ∀ i ∈ Icc L R, front J K p i

def Fset (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t R : ℝ) :=
  {w : ℝ × ℝ | w.1 ∈ Icc L l ∧ w.2 ∈ Ioc t R ∧ StraddleF J K p m w.1 w.2}

def Bset (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t r R : ℝ) :=
  {w : ℝ × ℝ | w.1 ∈ Ico L t ∧ w.2 ∈ Icc r R ∧ StraddleB J K p m w.1 w.2}

variable {J : Camera} {K : Knot} {p L l i j t r R : ℝ} {m : Mode}

theorem Target.short (h : Target J K p L t R) : R < L+1 := h.rp.trans h.pl

theorem Target.small (h : Target J K p L t R) (li : L ≤ i) (jr : j ≤ R) : j < i+1 :=
  jr.trans_lt (h.short.trans_le (by gcongr))

theorem back_live (live : ∀ u ∈ Icc i j, front J K p u) :
    ∀ u ∈ Icc (backwards j) (backwards i), front J K.back (-p) u := by
  intro u m
  rw [front,reverse_ray]
  exact live _ (reverse_icc m)

theorem Target.back (h : Target J K p L t R) :
    Target J K.back (-p) (backwards R) (backwards t) (backwards L) :=
  ⟨back_order h.tr,back_order h.lt,back_lt_neg.mpr h.pl,neg_lt_back_add.mpr h.rp,
    back_live h.live⟩

theorem near_of_closure {X : Type} [TopologicalSpace X] {S : Set X} {x : X}
    (h : x ∈ closure S) : ∃ᶠ y in 𝓝 x, y ∈ S :=
  frequently_iff.mpr fun w => mem_closure_iff_nhds.mp h _ w

theorem Target.Bcompact (h : Target J K p L t R) (v : Chosen J K p t)
    (fail : ¬ View.BoxAt K t) (no : ∀ i ∈ Ioc t R, ¬ Hard J K p t i)
    (k : t < r) : IsCompact (Bset J K p m L t r R) := by
  have sub : Bset J K p m L t r R ⊆ Icc L t ×ˢ Icc r R :=
    fun _ u => ⟨⟨u.1.1,u.1.2.le⟩,u.2.1⟩
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ sub
  apply isClosed_of_closure_subset
  rintro ⟨i,j⟩ mem
  obtain ⟨⟨li,it⟩,⟨rj,jr⟩⟩ := closure_minimal sub (isClosed_Icc.prod isClosed_Icc) mem
  have tj := k.trans_le rj
  have hi := h.live i ⟨li,it.trans (tj.le.trans jr)⟩
  have hj := h.live j ⟨(li.trans it).trans tj.le,jr⟩
  have all := near_of_closure mem
  have strict : i < t := by
    refine it.lt_of_ne ?_
    intro eq
    change i = t at eq
    subst i
    exact no _ ⟨tj,jr⟩ (v.end_B fail hj tj (h.small li jr) (all.mono fun _ z =>
      ⟨z.1.2,k.trans_le z.2.1.1,z.2.2⟩))
  exact ⟨⟨li,strict⟩,⟨rj,jr⟩,v.limit_B fail hi hj strict tj (h.small li jr)
    (all.mono fun _ z => z.2.2)⟩

theorem compact_forward (cp : IsCompact (Bset J K.back (-p) m
    (backwards R) (backwards t) (backwards l) (backwards L))) :
    IsCompact (Fset J K p m L l t R) := by
  have inv : Function.Involutive reversePair := by
    rintro ⟨i,j⟩
    simp only [reversePair,back_back]
  have c := cp.image reverse_continuous
  rw [Set.image_eq_preimage_of_inverse inv inv] at c
  convert c using 1
  ext w
  simp only [Fset,Bset,mem_preimage,mem_ofPred_eq,reversePair,StraddleF,mem_Ico,mem_Icc,
    mem_Ioc,backwards,sub_le_sub_iff_left,sub_lt_sub_iff_left,and_assoc,and_left_comm,and_comm]

theorem Target.Fcompact (h : Target J K p L t R) (v : Chosen J K p t)
    (fail : ¬ View.BoxAt K t) (no : ∀ i ∈ Ico L t, ¬ Hard J K p t i)
    (k : l < t) : IsCompact (Fset J K p m L l t R) := by
  apply compact_forward
  apply h.back.Bcompact v.back (fun e => fail (View.box_back_iff.mp e)) _ (sub_lt_sub_left k _)
  rintro i ⟨ti,il⟩ bad
  apply no (backwards i) ⟨le_sub_comm.mp il,sub_lt_comm.mp ti⟩
  simpa only [back_twice,neg_neg,back_back] using bad.back v.back

end
end Tame.Level

end
