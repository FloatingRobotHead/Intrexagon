module

public import Tame.TriangleTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle

theorem crossing_rows {A T S Z W V : Space} {y β q r l j : ℝ}
    (hy : 0 < y) (y1 : y < 1) (pb : 0 < β) (b1 : β < 1)
    (pq : 0 < q) (pr : 0 < r) (pl : 0 < l) (pj : 0 < j)
    (sum : r+l+j=1) (cross : (1-y) • A + y • V = (1-β) • Z + β • W)
    (pierce : (1-q) • T + q • S = r • ((1-β) • Z + β • W) + l • W + j • V) :
    ∃ v d : Coeff, markerCore v d ∧ Normal v ∧ Normal d ∧ v.1 = (1-q)/q ∧ d.1 = 0 ∧
      point A T Z W v = S ∧ point A T Z W d = V := by
  let z := β/y
  let w := (1-β)/y
  let a := (1-y)/y
  let t := j/q
  let m := r/q
  let b := l/q
  let c := (1-q)/q
  have hz := div_pos pb hy
  have hw := div_pos (sub_pos.mpr b1) hy
  have ha := div_pos (sub_pos.mpr y1) hy
  have ht := div_pos pj pq
  have hm := div_pos pr pq
  have hb := div_pos pl pq

  let k := t + m*y
  have tk : t < k := lt_add_of_pos_right _ (mul_pos hm hy)
  have hk := ht.trans tk
  let v : Coeff := (c,k*z+b,k*w,t*a)

  have rows {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (A T S Z W V : X)
      (e : (1-y) • A + y • V = (1-β) • Z + β • W)
      (p : (1-q) • T + q • S = r • ((1-β) • Z + β • W) + l • W + j • V) :
      z • W + w • Z - a • A = V ∧
        (-c) • T + (k*z+b) • W + (k*w) • Z - (t*a) • A = S := by
    have hit : y • (z • W + w • Z) = (1-β) • Z + β • W := by
      rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hy.ne',mul_div_cancel₀ _ hy.ne',add_comm]
    have tip : z • W + w • Z - a • A = V := by
      apply smul_right_injective X hy.ne'
      dsimp only
      rw [smul_sub,hit,smul_smul,mul_div_cancel₀ _ hy.ne',← e,add_sub_cancel_left]
    refine ⟨tip,?_⟩
    have mix : k • (z • W + w • Z) - (t*a) • A =
        t • V + m • ((1-β) • Z + β • W) := by
      unfold k
      rw [add_smul,mul_smul,mul_smul,hit,add_sub_right_comm,← smul_sub,tip]
    rw [neg_smul,add_assoc (-(c • T)),add_smul (k*z) b,mul_smul k z,mul_smul k w,
      add_right_comm (k • (z • W)),← smul_add,add_sub_assoc,add_sub_right_comm,mix,
      add_comm (t • V),add_right_comm (m • _),neg_add_eq_sub]
    apply smul_right_injective X pq.ne'
    dsimp only
    rw [smul_sub,smul_add,smul_add]
    simp only [smul_smul q,c,t,b,m,mul_div_cancel₀ _ pq.ne']
    rw [← p,add_sub_cancel_left]
  obtain ⟨sd,sv⟩ := rows (1:ℝ) 1 1 1 1 1 (by simp) (by simp [sum])
  obtain ⟨tip,res⟩ := rows A T S Z W V cross pierce
  refine ⟨v,nomD a z w,?_,by simpa [v,Normal] using sv,by simpa [nomD,Normal] using sd,
    rfl,rfl,res,by simpa [point,nomD] using tip⟩
  refine ⟨⟨add_pos (mul_pos hk hz) hb,mul_pos hk hw,mul_pos ht ha⟩,⟨hz,hw,ha⟩,?_,?_⟩
  · change k*w*z < (k*z+b)*w
    rw [add_mul (k*z) b,mul_right_comm k z w]
    exact lt_add_of_pos_right _ (mul_pos hb hw)
  change t*a*w < k*w*a
  rw [mul_right_comm t a w]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right tk hw) ha

end Tame.Triangle

end
