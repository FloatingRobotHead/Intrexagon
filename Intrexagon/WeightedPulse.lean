module

public import Intrexagon.Pulse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

abbrev Event := Strip × ℝ

def radius (u p : Z) := min 1 (dist p u)

theorem radius_nn (u p : Z) : 0 ≤ radius u p := le_min zero_le_one dist_nonneg
theorem radius_bd (u p : Z) : radius u p ≤ 1 := min_le_left _ _
theorem radius_zero (u : Z) : radius u u = 0 := by simp [radius]
theorem radius_pos {p u : Z} (h : p ≠ u) : 0 < radius u p :=
  lt_min zero_lt_one (dist_pos.mpr h)
theorem radius_cont (u : Z) : Continuous (radius u) :=
  continuous_const.min (continuous_id.dist continuous_const)
theorem radius_lip (u p q : Z) : |radius u p - radius u q| ≤ dist p q :=
  (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (by simp) (abs_dist_sub_le p q u))

namespace Patches
variable {ι : Type*} (P : Patches Event ι) (u : Z)

def drift (x : Event) := (1/100 : ℝ) • radius u x.1.2 • P.vec x

theorem drift_cont : Continuous (P.drift u) :=
  (continuous_const (y := (1/100:ℝ))).smul (((radius_cont u).comp continuous_fst.snd).smul P.cont)

theorem drift_small (x : Event) : ‖P.drift u x‖ ≤ 1 := by
  rw [drift,norm_smul,norm_smul,Real.norm_of_nonneg (radius_nn u _),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100)]
  exact (mul_le_of_le_one_left (mul_nonneg (radius_nn _ _) (norm_nonneg _))
    (by norm_num : (1/100:ℝ) ≤ 1)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (radius_bd _ _)).trans (P.bound x))

theorem drift_lip (x y : Event) :
    20 * dist (P.drift u x) (P.drift u y) ≤
      dist x.1 y.1 + radius u y.1.2 * dist x.2 y.2 := by
  have d : dist x.1.2 y.1.2 ≤ dist x.1 y.1 := by rw [Prod.dist_eq (x := x.1)]; exact le_max_right _ _
  have a : dist (radius u x.1.2 • P.vec x) (radius u y.1.2 • P.vec x) ≤ dist x.1 y.1 := by
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (P.bound x)).trans ((radius_lip _ _ _).trans d)
  have m := mul_nonneg (radius_nn u y.1.2) (dist_nonneg (x := x.2) (y := y.2))
  let L := dist x.1 y.1 + radius u y.1.2 * dist x.2 y.2
  have r : dist x.1 y.1 ≤ L := le_add_of_nonneg_right m
  have b : dist (radius u y.1.2 • P.vec x) (radius u y.1.2 • P.vec y) ≤ 2 * L := by
    rw [dist_smul₀,Real.norm_of_nonneg (radius_nn _ _)]
    apply (mul_le_mul_of_nonneg_left (P.vector_lip x y) (radius_nn _ _)).trans
    rw [mul_left_comm,Prod.dist_eq (x := x),mul_max_of_nonneg _ _ (radius_nn _ _)]
    exact mul_le_mul_of_nonneg_left
      (max_le ((mul_le_of_le_one_left dist_nonneg (radius_bd _ _)).trans r)
        (le_add_of_nonneg_left dist_nonneg)) zero_le_two
  rw [drift,drift,dist_smul₀,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100),← mul_assoc]
  have t := (dist_triangle _ _ _).trans (add_le_add (a.trans r) b)
  rw [← one_add_mul] at t
  exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 20 * (1/100))).trans
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left (dist_nonneg.trans r) (by norm_num))

end Patches
end
end Tame.Flow

end
