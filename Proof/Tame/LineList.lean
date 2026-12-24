module

public import Tame.BoxGaps
public import Tame.AvoidLevels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set
noncomputable section
variable (K : Knot) {τ w L : ℝ}

theorem chord_line {A V X Y : Space}
    (hx : X ∈ axisLine A V) (hy : Y ∈ axisLine A V) (ne : X ≠ Y) :
    axisLine X (Y-X) = axisLine A V := by
  let M := Submodule.span ℝ {V}
  change X - A ∈ M at hx
  change Y - A ∈ M at hy
  have diff : Y-X ∈ M := by
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem hy hx
  obtain ⟨r,er⟩ := Submodule.mem_span_singleton.mp diff
  have rn : r ≠ 0 := by
    intro z
    rw [z,zero_smul] at er
    exact (sub_ne_zero.mpr ne.symm) er.symm
  ext Z
  change Z-X ∈ Submodule.span ℝ {Y-X} ↔ Z-A ∈ M
  rw [← er,Submodule.span_singleton_smul_eq rn.isUnit]
  constructor
  · intro h
    simpa only [sub_add_sub_cancel] using M.add_mem h hx
  · intro h
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem h hx

theorem height_on_line {A V U W : Space} (u : U ∈ axisLine A V)
    (w : W ∈ axisLine A V) (ne : U ≠ W) (H : Space →ₗ[ℝ] ℝ)
    (eq : H W = H U) {Y} (on : Y ∈ axisLine A V) : H Y = H U := by
  rw [← chord_line u w ne] at on
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp on
  apply sub_eq_zero.mp
  rw [← map_sub,← hr,map_smul,map_sub,eq,sub_self,smul_zero]

def rationalLines : Set (Set Space) :=
  range fun p : ℚ × ℚ => axisLine (K.curve p.1) (K.curve p.2 - K.curve p.1)

theorem rational_of_arc (l : LineParam) {a b : ℝ} (lt : a < b)
    (arc : ∀ t ∈ Icc a b, K.curve t ∈ through K l) :
    through K l ∈ rationalLines K := by
  obtain ⟨q,aq,qb⟩ := exists_rat_btwn lt
  obtain ⟨r,qr,up⟩ := exists_rat_btwn (lt_min qb (lt_add_of_pos_right (q:ℝ) zero_lt_one))
  obtain ⟨rb,small⟩ := lt_min_iff.mp up
  exact ⟨(q,r),chord_line (A := K.curve l.1) (V := l.2) (arc q ⟨aq.le,qb.le⟩)
    (arc r ⟨(aq.trans qr).le,rb.le⟩) (knot_distinct K qr small)⟩

end
end Tame.Ray.Box

end
