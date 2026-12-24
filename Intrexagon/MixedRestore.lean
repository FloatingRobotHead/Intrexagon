module

public import Intrexagon.MixedMax

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l R : ℝ} {f : ℝ → Strip} {δ ε : ℝ}
  {M N : Strip ≃ₜ Strip} {u v : Z}

abbrev LowerMotion (f : ℝ → Strip) (L b c : ℝ) :=
  OrderedMotion f (Icc L b) (Icc b c) abovePlane

theorem LowerMotion.restore (a : LowerMotion f L b c) (εp : 0 < ε)
    (gap : ∀ i ∈ Icc L b, ∀ j ∈ Icc c t, (f i).1 + ε + ε ≤ (f j).1) :
    LowerMotion f L b t := by
  intro δ pos
  obtain ⟨M,m,k,v,u⟩ := a _ (lt_min pos εp)
  have mv (i) : |(M (f i)).1 - (f i).1| < ε := by
    have z := (k (f i)).trans_le (min_le_right _ _)
    rw [Prod.dist_eq,Real.dist_eq] at z
    exact (max_lt_iff.mp z).1
  refine ⟨M,m,fun x => (k x).trans_le (min_le_left _ _),v,?_⟩
  intro i mi j mj
  rcases le_total j c with l|l
  · exact u i mi j ⟨mj.1,l⟩
  intro _
  change (M (f i)).1 ≤ (M (f j)).1
  linarith only [gap i mi j ⟨l,mj.2⟩,(abs_lt.mp (mv i)).2,(abs_lt.mp (mv j)).1]

theorem trim_end (h : OrdArc J K p L t R) (m : b ∈ Ioo L t)
    (op : OpenHalves f L t R) (ct : ContinuousOn f (Icc L t)) :
    ∃ c ∈ Ioo b t, proj J K p c ≠ proj J K p b ∧ ∃ ε > 0,
      ∀ i ∈ Icc L b, ∀ j ∈ Icc c t, (f i).1 + ε + ε ≤ (f j).1 := by
  obtain ⟨x,mx,v⟩ := isCompact_Icc.exists_isMaxOn ⟨L,left_mem_Icc.mpr m.1.le⟩
    (ct.fst.mono (Icc_subset_Icc_right m.2.le))
  have l := op.below x ⟨mx.1,mx.2.trans_lt m.2⟩
  let ε := -(f x).1/3
  have q : (f x).1 + ε + ε < (f t).1 := by rw [op.zero]; unfold ε; linarith
  have a := (ct.fst t (right_mem_Icc.mpr h.lt.le)).eventually (lt_mem_nhds q)
  obtain ⟨u,w,⟨ut,tw⟩,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp a)
  obtain ⟨c,⟨y,z⟩,d,_⟩ := h.skip (m.1.le.trans (le_max_left _ _)) (max_lt m.2 ut) h.tr.le
    (proj J K p b)
  obtain ⟨bc,uc⟩ := max_lt_iff.mp y
  refine ⟨c,⟨bc,z⟩,d,ε,by unfold ε; linarith,?_⟩
  intro i mi j mj
  exact (add_le_add_left (add_le_add_left (v mi) ε) ε).trans
    (e ⟨uc.trans_le mj.1,mj.2.trans_lt tw⟩ ⟨(m.1.trans bc).le.trans mj.1,mj.2⟩).le

end
end Tame.Level

end
