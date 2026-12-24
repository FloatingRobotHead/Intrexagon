module

public import Tame.Statement
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set

private theorem slope_weight {d w u : ℝ} (hu : 0 < u) (h : d ∈ uIoo 0 (w*u)) :
    ∃ a : ℝ, 0 < a ∧ a < u ∧ a*w = d := by
  rw [uIoo_eq_union] at h
  rcases h with ⟨pos,less⟩ | ⟨less,neg⟩
  · have hw := pos_of_mul_pos_left (pos.trans less) hu.le
    exact ⟨d/w,div_pos pos hw,(div_lt_iff₀ hw).mpr (by rwa [mul_comm]),
      div_mul_cancel₀ d hw.ne'⟩
  · have hw := neg_of_mul_neg_left (less.trans neg) hu.le
    exact ⟨d/w,div_pos_of_neg_of_neg neg hw,(div_lt_iff_of_neg hw).mpr (by rwa [mul_comm]),
      div_mul_cancel₀ d hw.ne⟩

theorem mixed_slice {s y v t x w : ℝ} (hy : y < v) (hs : s < v) (ht : v < t)
    (h : x ∈ uIoo 0 (w*(t-v)/(t-y))) :
    ∃ i j k : ℝ, 0 < i ∧ 0 < j ∧ 0 < k ∧ i+j+k = 1 ∧
      v = k*s + i*y + j*t ∧ x = i*w := by
  have ty := sub_pos.mpr (hy.trans ht)
  rw [mul_div_assoc] at h
  obtain ⟨i,hi,bound,eq⟩ := slope_weight (div_pos (sub_pos.mpr ht) ty) h
  have i1 := bound.trans ((div_lt_one ty).mpr (sub_lt_sub_left hy t))

  have d := sub_pos.mpr i1
  have lo : (1-i)*s < v-i*y := lt_sub_iff_add_lt.mpr
    (convex_Iio (𝕜 := ℝ) v hs hy d.le hi.le (sub_add_cancel _ _))
  have up : v-i*y < (1-i)*t := by
    rw [sub_mul,one_mul,sub_lt_iff_lt_add,sub_add_eq_add_sub,← sub_sub_eq_add_sub,lt_sub_comm,← mul_sub]
    exact (lt_div_iff₀ ty).mp bound
  obtain ⟨a,b,ha,hb,ab,e⟩ := (Convex.mem_Ioo (lo.trans up)).mp ⟨lo,up⟩
  refine ⟨i,b*(1-i),a*(1-i),hi,mul_pos hb d,mul_pos ha d,?_,?_,eq.symm⟩
  · rw [add_assoc,← add_mul,add_comm b,ab,one_mul,add_sub_cancel]
  rw [add_right_comm,mul_assoc,mul_assoc b, e,sub_add_cancel]

theorem chord_coord (L : Space →ₗ[ℝ] ℝ) (O E F : Space) (t : ℝ) :
    L ((1-t) • E + t • F-O) = (1-t)*L (E-O) + t*L (F-O) := by
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  rw [mul_sub,mul_sub,sub_add_sub_comm,← add_mul,sub_add_cancel,one_mul]

theorem triangle_coord (L : Space →ₗ[ℝ] ℝ) (O X Y Z : Space) {i j k : ℝ}
    (total : i+j+k = 1) :
    L (i • X + j • Y + k • Z-O) = i*L (X-O) + j*L (Y-O) + k*L (Z-O) := by
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  rw [mul_sub,mul_sub,mul_sub,sub_add_sub_comm,sub_add_sub_comm,
    ← add_mul,← add_mul,total,one_mul]

theorem in_slice {O X Y Z Q : Space} {S G H : Space →ₗ[ℝ] ℝ}
    (sep : ∀ a b, S a = S b → G a = G b → H a = H b → a = b)
    (hx : H (X-O) = 0) (hy : H (Y-O) = 0) (hz : H (Z-O) = 0) (hq : H (Q-O) = 0)
    (gy : G (Y-O) = 0) (gz : G (Z-O) = 0)
    (xq : S (X-O) < S (Q-O)) (zq : S (Z-O) < S (Q-O)) (qy : S (Q-O) < S (Y-O))
    (slice : G (Q-O) ∈ uIoo 0 (G (X-O)*(S (Y-O)-S (Q-O))/(S (Y-O)-S (X-O)))) :
    ∃ i j k : ℝ, 0 < i ∧ 0 < j ∧ 0 < k ∧ i+j+k = 1 ∧ Q = i • X + j • Y + k • Z := by
  obtain ⟨i,j,k,pi,pj,pk,total,st,lat⟩ := mixed_slice xq zq qy slice
  refine ⟨i,j,k,pi,pj,pk,total,sub_left_inj.mp (sep (Q-O) _ ?_ ?_ ?_)⟩
  · rw [triangle_coord _ _ _ _ _ total,add_comm _ (k * _),← add_assoc]
    exact st
  · rw [triangle_coord _ _ _ _ _ total,gy,gz,mul_zero,mul_zero,add_zero,add_zero]
    exact lat
  simp only [triangle_coord _ _ _ _ _ total,hx,hy,hz,hq,mul_zero,add_zero]

end Tame.Triangle

end
