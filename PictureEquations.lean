module

public import PicEqSpan
public import PentagonBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Model Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

def narrowBound (m : ℕ) : ℝ := 4*A.upper*A.p m

theorem narrowBound_zero : Tendsto A.narrowBound atTop (𝓝 0) := by
  simpa only [mul_zero] using! A.p_zero.const_mul (4*A.upper)

namespace Cluster
variable {A} {m n : ℕ} {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def StationOrder (rev : Bool) : Prop :=
  let r := A.factor c.t (c.r false)
  let s := A.factor c.t (c.r true)
  if rev then s < r else r < s

def picture : Prop :=
  ∃ rev : Bool, c.StationOrder rev ∧
    let P := K.curve ∘ fiveTimes c.t rev
    Narrow (P 0) (P 1) (P 2) (P 3) (P 4) (A.narrowBound m)

theorem pentagon (pic : c.picture) :
    ∃ rev : Bool, c.StationOrder rev ∧ Pentagon (K.curve ∘ fiveTimes c.t rev) := by
  obtain ⟨rev,st,h⟩ := pic
  exact ⟨rev,st,⟨h.choose⟩⟩

private theorem station_swap (X F G : Space) (x p h : ℝ) :
    point X X G F (stationRow x (1-p) h) = point X X F G (stationRow x p (-h)) := by
  rw [station_eval,station_eval,sub_sub_cancel,add_comm (_ • G) (_ • F),← neg_sub G F,
    smul_neg,neg_smul]

theorem present (low : 2 * A.p m * A.upper ^ 2 < A.margin) : c.picture := by
  let r := A.factor c.t (c.r false)
  let s := A.factor c.t (c.r true)
  obtain ⟨hp,hp',hm,hmp,_,_,sq⟩ := A.sizes m n
  have gt (i) := (lt_add_of_pos_right (1 : ℝ) A.margin_pos).trans_le (c.bound i).1
  have diff : A.margin ≤ |r-s| := c.apart
  have small : A.p m ≤ 1-A.p m := by linarith only [hp']
  rcases le_total r s with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub] at diff
    have bd := sub_pos.mp (A.margin_pos.trans_le diff)
    obtain ⟨core,q⟩ := station_minors (gt false) bd (c.bound true).2 hp le_rfl
      small hm hmp sq (low.trans_le diff)
    refine ⟨false,bd,?_⟩
    simp only [Function.comp_apply,curve_fiveTimes]
    refine ⟨⟨_,_,core,station_normal ..,station_normal ..,rfl,rfl,?_,?_⟩,q⟩
    · rw [station_eval]
      exact c.red.symm
    rw [station_eval,neg_smul,← sub_eq_add_neg]
    exact c.blue.symm
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at diff
  have bd := sub_pos.mp (A.margin_pos.trans_le diff)
  obtain ⟨core,q⟩ := station_minors (gt true) bd (c.bound false).2 hp small
    (by rw [sub_sub_cancel]) hm hmp sq (low.trans_le diff)
  refine ⟨true,bd,?_⟩
  simp only [Function.comp_apply,curve_fiveTimes]
  refine ⟨⟨_,_,core,station_normal ..,station_normal ..,rfl,rfl,?_,?_⟩,q⟩
  · rw [station_swap,station_eval,neg_smul,← sub_eq_add_neg]
    exact c.blue.symm
  rw [station_swap,neg_neg,station_eval]
  exact c.red.symm

end Cluster
end
end Tame.Ray.Box.ScaleArray

end
