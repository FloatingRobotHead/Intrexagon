module

public import Intrexagon.PermitAngle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {g : ℝ → ℝ} {b c d : ℝ} {s : Bool}

theorem gap_before (ct : Continuous g) (bc : b < c) (nz : g c ≠ 0) :
    NonflatGap g b c := by
  obtain ⟨u,m,e⟩ := ((show ∀ᶠ i in 𝓝[<] c, i ∈ Ioo b c from Ioo_mem_nhdsLT bc).and
    ((ct.continuousAt.eventually_ne nz).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u,m,e⟩

theorem initial_end (ct : Continuous g) (bc : b < c) (cd : c < d) (zb : g b = 0)
    (nz : g c ≠ 0) (init : Initial g b d) (miss : ¬ Plus g b) :
    ∃ q ∈ Ioo b c, (∀ u ∈ Icc b q, g u = 0) ∧ q ∈ listed g ∧
      ∃ᶠ i in 𝓝 q, i ∈ Ioo b c ∧ 0 < g i := by
  let S := {i | i ∈ Ioo b c ∧ 0 < g i}
  have n : S.Nonempty := init.2 c ⟨bc,cd.le⟩ (gap_before ct bc nz)
  have bd : BddBelow S := ⟨b,fun _ e => e.1.1.le⟩
  let q := sInf S
  have pos : ∃ᶠ i in 𝓝 q, i ∈ Ioo b c ∧ 0 < g i :=
    mem_closure_iff_frequently.mp (csInf_mem_closure n bd)
  have bq : b < q := (le_csInf n (fun _ e => e.1.1.le)).lt_of_ne
    (fun e => miss (by rw [show b = q from e]; exact pos.mono fun _ u => u.2))
  obtain ⟨w,mw⟩ := n
  have qc : q < c := (csInf_le bd mw).trans_lt mw.1.2
  have zero (i) (m : i ∈ Ioo b q) : g i = 0 := by
    by_contra z
    obtain ⟨u,⟨bu,uq⟩,pu⟩ := init.2 q ⟨bq,(qc.trans cd).le⟩ ⟨i,m,z⟩
    exact uq.not_ge (csInf_le bd ⟨⟨bu,uq.trans qc⟩,pu⟩)
  have end0 : g q = 0 := tendsto_nhds_unique_of_eventuallyEq
    ((ct.tendsto q).mono_left (nhdsWithin_le_nhds (s := Iio q))) tendsto_const_nhds
    ((show ∀ᶠ i in 𝓝[<] q, i ∈ Ioo b q from Ioo_mem_nhdsLT bq).mono zero)
  have all (i) (m : i ∈ Icc b q) : g i = 0 := by
    rcases m.1.eq_or_lt with rfl|bi
    · exact zb
    rcases m.2.eq_or_lt with rfl|iq
    · exact end0
    exact zero _ ⟨bi,iq⟩
  exact ⟨q,⟨bq,qc⟩,all,⟨pos.mono (fun _ u => u.2.ne'),Or.inr ⟨b,bq,all⟩⟩,pos⟩

theorem initial_oriented (ct : Continuous g) (bc : b < c) (cd : c < d) (zb : g b = 0)
    (nz : g c ≠ 0) (init : Initial (orients s g) b d) (miss : ¬ Plus (orients s g) b) :
    ∃ q ∈ Ioo b c, (∀ u ∈ Icc b q, g u = 0) ∧ q ∈ listed g ∧
      ∃ᶠ i in 𝓝 q, i ∈ Ioo b c ∧ 0 < orients s g i := by
  have cv : Continuous (orients s g) := by cases s <;> simp [orients,ct,ct.neg]
  obtain ⟨q,m,y,l,w⟩ := initial_end cv bc cd ((orients_zero s g b).mpr zb)
    (fun e => nz ((orients_zero s g c).mp e)) init miss
  refine ⟨q,m,fun _ e => (orients_zero s g _).mp (y _ e),?_,w⟩
  simpa only [listed,ne_eq,orients_zero] using l

end
end Tame.Level

end
