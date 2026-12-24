module

public import Intrexagon.FreeCut

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Flow Turn Stack Chord
noncomputable section

variable {J : Camera} {K : Knot} {p L t R i j ε k : ℝ} {m : Mode}

theorem OrderedSides.offset_pair (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (mi : i ∈ Icc t R) (mj : j ∈ Icc t R)
    (x : (proj J K p i).1 = (proj J K p j).1)
    (y : ordinate J K p i = ordinate J K p j)
    (z : alt J K p j < alt J K p i) :
    offset J K p t R i ≤ offset J K p t R j := by
  by_cases iz : ordinate J K p i = 0
  · have tail (u) (mu : u ∈ Icc t R) (e : ordinate J K p u = 0) : u ∈ zeroTail J K p t := by
      have h := (s.live _ (Icc_subset_Icc_left s.lt.le mu)).level_iff.mpr e
      rw [level_zero] at h
      exact ⟨mu.1,h⟩
    rcases (offset_nonneg J K p t R i).eq_or_lt with h|pos
    · exact h.ge.trans (offset_nonneg _ _ _ _ _ _)
    exact (s.strict_offset v (tail j mj (y.symm.trans iz)) (tail i mi iz) x.symm z pos).le
  rw [s.off_zero (Icc_subset_Icc_left s.lt.le mi) iz]
  exact offset_nonneg _ _ _ _ _ _

theorem OrderedSides.shift_bound (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε)
    (mi : i ∈ Icc t R) (mj : j ∈ Icc t R)
    (x : (proj J K p i).1 = (proj J K p j).1)
    (z : alt J K p j < alt J K p i) {w : ℝ}
    (cmp : w * (ordinate J K p j - ordinate J K p i) ≤ 0 ∧
      (ordinate J K p i = ordinate J K p j → ordinate J K p i = k))
    (sg : k = 0 → 0 ≤ w * ε) :
    w * (shiftedY J K p t R ε j - shiftedY J K p t R ε i) ≤ 0 := by
  have li := Icc_subset_Icc_left s.lt.le mi
  have lj := Icc_subset_Icc_left s.lt.le mj
  rcases lt_trichotomy (ordinate J K p i) (ordinate J K p j) with a|e|a
  · exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_left cmp.1 (sub_pos.mpr a))
      (sub_nonneg.mpr (s.move_le sig li lj a).le)
  · rw [shiftedY,shiftedY,e,sub_sub_sub_cancel_left,← mul_sub,← mul_assoc]
    by_cases zero : k = 0
    · exact mul_nonpos_of_nonneg_of_nonpos (sg zero) (sub_nonpos.mpr (s.offset_pair v mi mj x e z))
    have nz := (cmp.2 e).trans_ne zero
    rw [s.off_zero li nz,s.off_zero lj (e.symm.trans_ne nz),sub_zero,mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (nonneg_of_mul_nonpos_left cmp.1 (sub_neg.mpr a))
    (sub_nonpos.mpr (s.move_le sig lj li a).le)

variable {b : ℝ}

theorem OrderedSides.faults_before (s : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (tb : t < b) (br : b < R) :
    conflicts (shifted J K p t R ε) (Icc t b) (Icc b R) ⊆
    conflicts (Chord.image J K p) (Icc t b) (Icc b R) := by
  rintro i ⟨mi,j,mj,z,e⟩
  exact ⟨mi,j,mj,z,s.refines sig (Icc_subset_Icc s.lt.le br.le mi)
    (Icc_subset_Icc_left (s.lt.trans tb).le mj) e⟩

theorem OrderedSides.safe_shift {side : Bool} (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε)
    (cut : FreeCut J K p t b R)
    (mi : i ∈ Icc t b) (e : ordinate J K p i = k)
    (init : Initial (orients side (level J K p k)) i b) :
    safeAgainst (shifted J K p t R ε) (Icc t b) (Icc b R) i (weight side) := by
  intro j m z y
  have mj := isClosed_Icc.closure_subset m
  have u := Icc_subset_Icc_left s.lt.le (cut.left mi)
  have w := Icc_subset_Icc_left s.lt.le (cut.right mj)
  have d : Bond J K p j i := ⟨s.live _ w,s.live _ u,(s.refines sig u w y).symm,z⟩
  have miss : ¬ Far (orients side (level J K p k)) j i := by
    intro far
    apply cut.free i mi j mj d
    rw [e]
    have h := extend_initial init mj.1
    cases side with
    | true => exact Or.inl ⟨h,far⟩
    | false => exact Or.inr ⟨h,far⟩
  have sg : k = 0 → 0 ≤ weight side * ε := by
    intro zero
    obtain ⟨_,⟨l,r⟩,_⟩ := init.1
    obtain ⟨x,hx,q⟩ := init.2 b ⟨l.trans r,le_rfl⟩ init.1
    rw [zero,level_zero] at q
    have h := s.clean_sign sig ⟨u.1.trans hx.1.le,hx.2.le.trans cut.bc.le⟩
    cases side with
    | true => exact (nonneg_of_mul_nonneg_left h q).trans_eq (one_mul ε).symm
    | false =>
      change 0 ≤ -1 * ε
      rw [neg_one_mul,neg_nonneg]
      exact not_lt.mp fun bad => (mul_neg_of_pos_of_neg bad (neg_pos.mp q)).not_ge h
  filter_upwards [d.missing_bound miss] with r o g
  exact s.shift_bound v sig (cut.left g.1) (cut.right g.2.1) g.2.2.2 g.2.2.1 o sg

theorem OrderedSides.shifted_clearable (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε)
    (cut : FreeCut J K p t b R) :
    clearable (shifted J K p t R ε) (Icc t b) (Icc b R) := by
  intro T sub c
  have inc := sub.trans (s.faults_before sig cut.ab cut.bc)
  obtain ⟨k,eq⟩ := cut.signs.constant (fun _ a => cut.live _ (cut.left a))
    (fun _ a => cut.live _ (cut.right a)) inc c
  rcases cut.choose inc c eq with a|a
  · exact Or.inl fun i n => s.safe_shift (side := true) v sig cut (inc n).1 (eq i n) (a i n)
  exact Or.inr fun i n => s.safe_shift (side := false) v sig cut (inc n).1 (eq i n) (a i n)

end
end Tame.Level

end
