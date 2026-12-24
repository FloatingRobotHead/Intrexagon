module

public import CommonRecord
public import EqualTaperArc

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {P I : Set Space} {ε : ℝ}

theorem taper_cuts (hi : SectionInterval K P I) (E : PlaneEquation P)
    (ini : ArmEnd K E.H E.d I false) (term : ArmEnd K (-E.H) (-E.d) I true)
    (pos : 0 < ε) {S : Set Space} (op : IsOpen S) (sub : I ⊆ S) {x : ℝ} (off : K.curve x ∉ I) :
    ∃ l a b r, l < a ∧ a < b ∧ b < r ∧ r < l+1 ∧ I = K.curve '' Icc a b ∧
      K.curve '' Icc l r ⊆ S ∧
      0 < E.H (K.curve l) - E.d ∧ E.H (K.curve r) - E.d < 0 ∧
      (∀ s ∈ Icc l a, |E.H (K.curve s) - E.d| < ε) ∧
      (∀ s ∈ Icc b r, |E.H (K.curve s) - E.d| < ε) := by
  have cp : IsClosed P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  obtain ⟨a,b,xa,ab,bx,eq,start,stop⟩ := hi.cuts cp off ini term
  have ha : K.curve a ∈ I := eq.symm ▸ mem_image_of_mem _ (left_mem_Icc.mpr ab.le)
  have hb : K.curve b ∈ I := eq.symm ▸ mem_image_of_mem _ (right_mem_Icc.mpr ab.le)
  have near (y) (hy : K.curve y ∈ I) :
      ∀ᶠ s in 𝓝 y, |E.H (K.curve s) - E.d| < ε := by
    have pl := hi.on_plane hy
    rw [E.plane] at pl
    have c := ((E.H.continuous_of_finiteDimensional.comp K.continuous).sub (continuous_const
      (y := E.d))).abs
    exact (c.tendsto y).eventually_lt_const (by
      simpa [show E.H (K.curve y) = E.d from pl] using pos)
  have around (y) (hy : K.curve y ∈ I) := (near y hy).and
    (K.continuous.continuousAt (op.mem_nhds (sub hy)))
  obtain ⟨l₀,u,⟨la,au⟩,left⟩ := mem_nhds_iff_exists_Ioo_subset.mp (around _ ha)
  obtain ⟨w,r₀,⟨wb,br⟩,right⟩ := mem_nhds_iff_exists_Ioo_subset.mp (around _ hb)
  obtain ⟨l,⟨⟨xl,la'⟩,high⟩,ll⟩ := (start.and_eventually (lt_mem_nhds la)).exists
  obtain ⟨r,⟨⟨br',rx⟩,low⟩,rr⟩ := (stop.and_eventually (gt_mem_nhds br)).exists
  have L (y) (hy : y ∈ Icc l a) := left (show y ∈ Ioo l₀ u from ⟨ll.trans_le hy.1,hy.2.trans_lt au⟩)
  have R (y) (hy : y ∈ Icc b r) := right (show y ∈ Ioo w r₀ from ⟨wb.trans_le hy.1,hy.2.trans_lt rr⟩)
  refine ⟨l,a,b,r,la',ab,br',rx.trans (add_lt_add_left xl 1),eq,?_,sub_pos.mpr high,
    sub_neg.mpr (by simpa using low),fun y h => (L y h).1,fun y h => (R y h).1⟩
  rintro _ ⟨u,⟨lu,ur⟩,rfl⟩
  rcases le_total u a with ua|au
  · exact (L u ⟨lu,ua⟩).2
  rcases le_total b u with bu|ub
  · exact (R u ⟨bu,ur⟩).2
  exact sub (by rw [eq]; exact ⟨u,⟨au,ub⟩,rfl⟩)

end
end Tame.Ray.Box.Common

end
