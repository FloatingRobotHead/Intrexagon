module

public import Intrexagon.HalfTarget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

structure UpperCut (J : Camera) (K : Knot) (p L l t : ℝ) : Prop where
  bond : Bond J K p t l
  top : ∀ i ∈ Ioc l t, proj J K p i = proj J K p t → alt J K p i < alt J K p l
  guard : Backward J K p l t ∨ SideZero (signal J K p) L t

variable {J : Camera} {K : Knot} {p L l t R i : ℝ} {g : ℝ → ℝ}

theorem UpperFrom.back (h : UpperFrom J K p t (𝓝[>] t)) (v : Chosen J K p t) :
    UpperFrom J K.back (-p) (backwards t) (𝓝[<] (backwards t)) := by
  unfold UpperFrom
  rw [site_eq (back_on v.mark)]
  exact (back_nhds t).1.frequently (h.mono fun _ u => u.back)

theorem share_active (h : ∀ i ∈ Ioo l t, Shares g t i) (gap : NonflatGap g l t) :
    Active g l t := by
  rcases initial_choice gap with a|a
  · obtain ⟨i,hi,b⟩ := a.2 t ⟨(gap.choose_spec.1.1.trans gap.choose_spec.1.2),le_rfl⟩ gap
    exact Or.inl ⟨a,Or.inl ((h i hi).1 (fun e => (e.self_of_nhds b).elim))⟩
  obtain ⟨i,hi,b⟩ := a.2 t ⟨(gap.choose_spec.1.1.trans gap.choose_spec.1.2),le_rfl⟩ a.1
  have n : g i < 0 := by simpa using b
  exact Or.inr ⟨a,Or.inl ((plus_neg _ _).mpr ((h i hi).2
    (fun e => (e.self_of_nhds n).elim)))⟩

theorem Stable.at_upper (s : Stable J K p L t R) (ll : L < l) (lt : l < t)
    (b : Bond J K p t l) : Backward J K p l t ∨ SideZero (signal J K p) L t := by
  rcases s.lside _ lt with h|h
  · have act := share_active (fun i hi => s.share i ⟨(ll.trans hi.1).le,(hi.2.trans s.tr).le⟩) h
    exact Or.inl ⟨_,_,_,s.v.mate b.high b.same.symm,s.v.mark,
      by rw [← on_alt s.v.mark]; exact b.lt,act⟩
  exact Or.inr h

theorem Stable.highest (s : Stable J K p L t R) (up : UpperFrom J K p t (𝓝[<] t))
    {u : ℝ} (ut : u < t) : ∃ l ∈ Ioo (max L u) t, UpperCut J K p L l t := by
  obtain ⟨x,⟨mx,xt⟩,z,zt,site⟩ := frequently_iff.mp up (Ioo_mem_nhdsLT (max_lt s.lt ut))
  have lx := (max_lt_iff.mp mx).1
  have inc : Icc x t ⊆ Icc L R := Icc_subset_Icc lx.le s.tr.le
  have hf := (s.cont_proj.mono inc).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := proj J K p t))
  have same : proj J K p x = proj J K p t := by rw [on_proj site,on_proj s.v.mark]
  have xm : x ∈ Icc x t ∩ proj J K p ⁻¹' {proj J K p t} := ⟨⟨le_rfl,xt.le⟩,same⟩
  obtain ⟨l,⟨⟨xl,lt⟩,eq⟩,hi⟩ := (isCompact_Icc.of_isClosed_subset hf inter_subset_left).exists_isMaxOn
    ⟨x,xm⟩ (s.cont_alt.mono (inter_subset_left.trans inc))
  have tl : alt J K p t < alt J K p l := by
    apply lt_of_lt_of_le _ (hi xm)
    rwa [on_alt site,on_alt s.v.mark]
  have lt' := lt.lt_of_ne (by rintro rfl; exact tl.false)
  have ll := lx.trans_le xl
  have b : Bond J K p t l :=
    ⟨on_front s.v.mark,s.live l (inc ⟨xl,lt⟩),Eq.symm eq,tl⟩
  refine ⟨l,⟨mx.trans_le xl,lt'⟩,b,?_,s.at_upper ll lt' b⟩
  rintro i ⟨li,it⟩ e
  exact (hi (a := i) ⟨⟨xl.trans li.le,it⟩,e⟩).lt_of_ne
    (s.diff_alt s.v.faithful ll.le li (it.trans s.tr.le) (b.same.symm.trans e.symm)).symm

end
end Tame.Level

end
