module

public import Intrexagon.Passage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Metric Ray
noncomputable section
variable {K : Knot} {G : Space ≃ₜ Strip} {L a b R : ℝ} {P Q : Set ℝ}

theorem Window.cube_passages (w : Window (trace G K) L a b R)
    (cover : P ∪ Q = Icc L a ∪ Icc b R)
    (chart : ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ Encloses (Chunk (trace G K) P)
      (Chunk (trace G K) (Icc a b)) (Chunk (trace G K) Q) H) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ (∀ y, ‖H (G y)‖ ≤ 1 → ‖G y‖ ≤ 1) ∧
      ∀ i ∈ Ico a (a+1),
        (‖H (G (K.curve i))‖ < 1 ↔ a < i ∧ i < b) ∧
        (‖H (G (K.curve i))‖ ≤ 1 ↔ i ≤ b) := by
  let k := trace G K
  have inj := trace_inj G K w.len
  have out {i : ℝ} (hi : i ∈ Icc L a ∪ Icc b R)
      (bi : ‖k i‖ ≤ 1) : k i ∈ Chunk k P ∪ Chunk k Q := by
    rw [← cover] at hi
    rcases hi with hi | hi
    · exact Or.inl (Chunk.mem.mpr ⟨mem_image_of_mem k hi,bi⟩)
    exact Or.inr (Chunk.mem.mpr ⟨mem_image_of_mem k hi,bi⟩)
  have inner {i : ℝ} (hi : i ∈ Ioo a b) : k i ∉ Chunk k P ∪ Chunk k Q := by
    intro bad
    have mem : k i ∈ k '' (P ∪ Q) := by
      rw [image_union]
      exact bad.imp (fun hx => hx.1) (fun hy => hy.1)
    rw [cover] at mem
    obtain ⟨j,hj,e⟩ := mem
    have eq := inj (w.ends_inside hj) (w.inside (Ioo_subset_Icc_self hi)) e
    rw [eq] at hj
    exact hj.elim (fun h => hi.1.not_ge h.2) (fun h => hi.2.not_ge h.1)
  obtain ⟨F,ap,inside,closed,op,ext,bd⟩ := chart
  refine ⟨F,ap,fun y => inside (G y),?_⟩
  intro i hi
  change (‖F (k i)‖ < 1 ↔ _) ∧ (‖F (k i)‖ ≤ 1 ↔ _)
  have f (j : ℝ) (hj : j ∈ Icc a b) : k j ∈ Chunk k (Icc a b) :=
    Chunk.mem.mpr ⟨mem_image_of_mem k hj,(w.inner j hj).le⟩
  have upper (ib : i ≤ b) : ‖F (k i)‖ ≤ 1 := closed _ (f _ ⟨hi.1,ib⟩)
  have lower (bi : b < i) : 1 < ‖F (k i)‖ := by
    by_contra! e
    have bi' := inside _ e
    have exterior : k i ∈ Chunk k P ∪ Chunk k Q := by
      rcases le_or_gt i R with ir|ri
      · exact out (Or.inr ⟨bi.le,ir⟩) bi'
      rcases le_or_gt i (L+1) with il|li
      · exact False.elim ((w.remote _ ⟨ri.le,il⟩).not_ge bi')
      have per : k (i-1) = k i := congrArg G (K.periodic.sub_eq i)
      rw [← per] at bi' ⊢
      exact out (Or.inl ⟨by linarith,by linarith [hi.2]⟩) bi'
    have notmid : k i ∉ Chunk k (Icc a b) := by
      rintro ⟨⟨j,hj,eq⟩,_⟩
      exact knot_distinct K (hj.2.trans_lt bi) (by linarith [hi.2,hj.1]) (G.injective eq)
    exact (ext _ exterior notmid).not_ge e
  refine ⟨⟨fun h => ?_,fun cin => op _ (f _ (Ioo_subset_Icc_self cin)) (inner cin)⟩,
    ⟨fun h => le_of_not_gt (fun bi => (lower bi).not_ge h),upper⟩⟩
  have ib := le_of_not_gt (fun bi => (lower bi).not_ge h.le)
  have bi' := inside _ h.le
  refine ⟨hi.1.lt_of_ne ?_,ib.lt_of_ne ?_⟩
  · intro e
    exact h.not_ge (bd _ (out (Or.inl ⟨w.la.le.trans_eq e,e.ge⟩) bi'))
  · intro e
    exact h.not_ge (bd _ (out (Or.inr ⟨e.ge,e.le.trans w.br.le⟩) bi'))

theorem Division.cube_passages (d : Division (trace G K) L a b R P Q)
    (w : Window (trace G K) L a b R) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ (∀ y, ‖H (G y)‖ ≤ 1 → ‖G y‖ ≤ 1) ∧
      ∀ i ∈ Ico a (a+1),
        (‖H (G (K.curve i))‖ < 1 ↔ a < i ∧ i < b) ∧
        (‖H (G (K.curve i))‖ ≤ 1 ↔ i ≤ b) :=
  w.cube_passages d.cover
    (d.layers w (G.continuous.comp K.continuous) (trace_inj G K w.len)).cube

end
end Tame.Stack

end
