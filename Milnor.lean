module

public import Planes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Tame
open Set Direct

def SixAt (K : Knot) (H : Form) (s : ℝ) : Prop := H ≠ 0 ∧
    ∃ x : Fin 6 → Space, (∀ i, x i ∈ range K.curve ∩ {p | H p = s}) ∧
      Function.Injective (fun i => connectedComponentIn (range K.curve ∩ {p | H p = s}) (x i))

def SixSections (K : Knot) : Prop := ∃ H s, SixAt K H s

lemma six_at (K : Knot) (t : Fin 6 → ℝ) (ord : StrictMono t)
    (m : ∀ i, t i ∈ Ico 0 1) {H : Form} {s : ℝ}
    (alts : Zigzag (K.curve ∘ t) H s) : SixAt K H s := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := alts
  simp only [Function.comp_apply] at h0 h1 h2 h3 h4 h5
  have nz : H ≠ 0 := by rintro rfl; simp at h0 h1; linarith
  let S := range K.curve ∩ {p | H p = s}
  have off (i) : K.curve (t i) ∉ S := by
    rintro ⟨_,h⟩
    change H (K.curve (t i)) = s at h
    fin_cases i <;> norm_num at h <;> linarith
  let u (i : Fin 6) := if i = 5 then t 0+1 else t (i+1)
  have step (i : Fin 6) : i ≠ 5 → i < i+1 := by revert i; decide
  have hit (i : Fin 6) : ∃ z ∈ Ioo (t i) (u i), H (K.curve z) = s := by
    have lt : t i < u i := by
      unfold u; split
      · linarith [(m i).2,(m 0).1]
      · exact ord (step i ‹_›)
    have diff : s ∈ Ioo (H (K.curve (t i))) (H (K.curve (u i))) ∨
        s ∈ Ioo (H (K.curve (u i))) (H (K.curve (t i))) := by
      fin_cases i <;> norm_num [u,K.periodic (t 0),Fin.reduceAdd] <;> tauto
    have c := (H.continuous_of_finiteDimensional.comp K.continuous).continuousOn (s:=Icc (t i) (u i))
    exact diff.elim (fun h => intermediate_value_Ioo lt.le c h) (fun h => intermediate_value_Ioo' lt.le c h)
  choose z hz e using hit
  refine ⟨nz,K.curve ∘ z,fun i => ⟨mem_range_self _,e i⟩,?_⟩
  have sep (i j : Fin 6) (lt : i < j) :
      connectedComponentIn S (K.curve (z i)) ≠ connectedComponentIn S (K.curve (z j)) := by
    apply separate_arcs K S inter_subset_left (m 0).1 (m j).2 (off 0) (off j)
      ⟨mem_range_self _,e i⟩ ⟨mem_range_self _,e j⟩
    · refine ⟨z i,⟨(ord.monotone (Fin.zero_le i)).trans (hz i).1.le,(hz i).2.le.trans ?_⟩,rfl⟩
      rw [show u i = t (i+1) from ite_eq_right (by omega)]
      exact ord.monotone ((show ∀ i j : Fin 6, i < j → i+1 ≤ j by decide) i j lt)
    rcases le_total (z j) 1 with h|h
    · exact ⟨z j,Or.inr ⟨(hz j).1.le,h⟩,rfl⟩
    have hi : u j ≤ t 0 + 1 := by unfold u; split <;> linarith [(m (j+1)).2,(m 0).1]
    exact ⟨z j - 1,Or.inl ⟨by linarith,by linarith [(hz j).2]⟩,K.periodic.sub_eq (z j)⟩
  intro i j eq
  exact le_antisymm (le_of_not_gt fun h => sep j i h eq.symm) (le_of_not_gt fun h => sep i j h eq)
end Tame

end
