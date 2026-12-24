module

public import Intrexagon.HalfSheet

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Turn PL Stack Flow Chord Support Placed
noncomputable section

def FlatRange (J : Camera) (K : Knot) (p : ℝ) (I : Set ℝ) :=
  ∀ i ∈ I, signal J K p i = 0

variable {J : Camera} {K : Knot} {p L t R ε : ℝ} {m : Mode} {f : ℝ → Strip} {I : Set ℝ}

theorem FlatRange.zero (c : FlatRange J K p I) {i : ℝ} (mi : i ∈ I) :
    ordinate J K p i = 0 := by
  change alt J K p i * signal J K p i = 0
  rw [c i mi,mul_zero]

theorem OrderedSides.flat_left (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (d : Parted J K p L t R ε f) (c : FlatRange J K p (Icc L t)) :
    LeftCut f L t := by
  apply d.split.left_by (s.track v) d.left
  intro l ml
  left
  intro i mi j mj _ _
  change ordinate J K p j ≤ ordinate J K p i
  rw [c.zero (Icc_subset_Icc_right ml.2.le mi),c.zero (Icc_subset_Icc_left ml.1.le mj)]

theorem OrderedSides.offset_order (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (c : FlatRange J K p (Icc t R)) {i j : ℝ}
    (mi : i ∈ Icc t R) (mj : j ∈ Icc t R)
    (lt : alt J K p j < alt J K p i) (x : (proj J K p i).1 = (proj J K p j).1) :
    offset J K p t R i ≤ offset J K p t R j := by
  rcases (offset_nonneg J K p t R i).eq_or_lt with z|pos
  · exact z.ge.trans (offset_nonneg _ _ _ _ _ _)
  exact (s.strict_offset v ⟨mj.1,c _ mj⟩ ⟨mi.1,c _ mi⟩ x.symm lt pos).le

theorem OrderedSides.flat_right (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (d : Parted J K p L t R ε f) (c : FlatRange J K p (Icc t R)) :
    RightCut f t R := by
  apply d.split.right_by (s.shift_track v d.sign) d.right
  intro r mr
  have o (i) (mi : i ∈ Icc t r) (j) (mj : j ∈ Icc r R)
      (lt : alt J K p j < alt J K p i) (x : (proj J K p i).1 = (proj J K p j).1) :=
    s.offset_order v c (Icc_subset_Icc_right mr.2.le mi) (Icc_subset_Icc_left mr.1.le mj) lt x
  rcases le_total 0 ε with plus|minus
  · left
    intro i mi j mj lt x
    change shiftedY J K p t R ε j ≤ shiftedY J K p t R ε i
    rw [shiftedY,shiftedY,c.zero (Icc_subset_Icc_right mr.2.le mi),c.zero (Icc_subset_Icc_left mr.1.le mj)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (o i mi j mj lt x) plus) _
  right
  intro i mi j mj lt x
  change shiftedY J K p t R ε i ≤ shiftedY J K p t R ε j
  rw [shiftedY,shiftedY,c.zero (Icc_subset_Icc_right mr.2.le mi),c.zero (Icc_subset_Icc_left mr.1.le mj)]
  exact sub_le_sub_left (mul_le_mul_of_nonpos_left (o i mi j mj lt x) minus) _

end
end Tame.Level

end
