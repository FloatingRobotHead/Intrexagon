module

public import Tame.StandardTorusProfiles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.OneHole.Extraction.SideDiagram
noncomputable section

theorem gauge_cut {p : ScreenPlane} (pn : p ≠ 0) :
    let x := 2*(p.1+p.2)
    let d := |p.2-p.1|
    (pentagonGauge p ≤ triangleGauge p ↔ x ≤ d) ∧
    (pentagonGauge p < triangleGauge p ↔ x < d ∧ d ≠ 0) := by
  dsimp only [triangleGauge,pentagonGauge]
  have b : (p.1+p.2)/4 ≤ pentagonGauge p := (le_max_left _ _).trans (le_max_right _ _)
  have top : (p.1+p.2)/6 < pentagonGauge p := by
    rcases le_or_gt (p.1+p.2) 0 with n|n
    · exact (div_nonpos_of_nonpos_of_nonneg n (by norm_num)).trans_lt (gauges_pos pn).2
    exact (div_lt_div_of_pos_left n (by norm_num) (by norm_num)).trans_le b
  unfold pentagonGauge at top
  rw [le_max_iff,lt_max_iff,or_iff_left top.not_ge,or_iff_left top.not_gt]

  generalize hd : |p.2-p.1| = d
  generalize p.1+p.2 = u
  have n : 0 ≤ d := hd ▸ abs_nonneg (p.2-p.1)
  have lower (h : 2*u ≤ d) : u/4 ≤ d/4 :=
    div_le_div_of_nonneg_right (((le_div_iff₀' zero_lt_two).mpr h).trans (half_le_self n)) (by norm_num)
  have eq : (d-u)/2 = d/4 + (d-2*u)/4 := by ring
  have a : d/4 ≤ (d-u)/2 ↔ 2*u ≤ d := by
    rw [eq,le_add_iff_nonneg_right,le_div_iff₀ (by norm_num),zero_mul,sub_nonneg]
  have f : d/4 < (d-u)/2 ↔ 2*u < d := by
    rw [eq,lt_add_iff_pos_right,div_pos_iff_of_pos_right (by norm_num),sub_pos]
  have l : (-d-u)/2 < (d-u)/2 ↔ d ≠ 0 := by
    rw [div_lt_div_iff_of_pos_right zero_lt_two,sub_lt_sub_iff_right,neg_lt_self_iff,n.lt_iff_ne']
  simp only [max_le_iff,max_lt_iff]
  exact ⟨⟨fun h => a.mp h.1,fun h => ⟨a.mpr h,(lower h).trans (a.mpr h),
    div_le_div_of_nonneg_right (sub_le_sub_right (neg_le_self n) _) zero_le_two⟩⟩,
    ⟨fun h => ⟨f.mp h.1,l.mp h.2.2⟩,fun h =>
      ⟨f.mpr h.1,(lower h.1.le).trans_lt (f.mpr h.1),l.mpr h.2⟩⟩⟩

end
end Tame.OneHole.Extraction.SideDiagram

end
