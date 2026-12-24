module

public import Tame.Annulus
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray
open Set Metric
noncomputable section
variable {K : Knot} {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

structure Straight (K : Knot) {τ : ℝ} (z : Base τ) (a b : Time) (r s : ℝ) : Prop where
  positive : 0 < τ
  firstGap : 0 < a.val
  secondGap : a.val < z.2.val
  thirdGap : z.2.val < b.val
  fourthGap : b.val < 1
  distinct : r ≠ s
  redHit : secant K z r = travel K (z,a)
  blueHit : secant K z s = travel K (z,b)
  redProgress : 0 < progress (range K.curve) (secant K) z r
  blueProgress : 0 < progress (range K.curve) (secant K) z s

theorem station_segment (K : Knot) (z : Base τ) (x y : ℝ) :
    segment ℝ (secant K z x) (secant K z y) = secant K z '' uIcc x y := by
  rw [← segment_eq_uIcc,segment_eq_image',segment_eq_image',image_image]
  apply image_congr
  intro t _
  simp only [smul_eq_mul]
  unfold secant
  module

theorem station_pos (K : Knot) (ht : 0 < τ) {r : ℝ}
    (h : 0 < progress (range K.curve) (secant K) z r) : 0 < r := by
  by_contra! hn
  have m := progress_mono (K := range K.curve) (secant_isometry K ht z) hn
  rw [progress_zero] at m
  exact (not_lt.mpr m) h

theorem barrier (K : Knot) (ht : 0 < τ) {r x : ℝ}
    (h : 0 < progress (range K.curve) (secant K) z r) (hx : x ≤ 0) :
    ¬ segment ℝ (secant K z x) (secant K z r) ⊆ range K.curve := by
  rw [station_segment]
  intro sub
  have g := (primitive_eq_iff ((continuous_infDist_pt (range K.curve)).comp
    (secant_isometry K ht z).continuous) (fun _ => infDist_nonneg) (station_pos K ht h)).mpr
    (fun t ht' => infDist_zero_of_mem (sub (mem_image_of_mem _
      (mem_uIcc.mpr (Or.inl ⟨hx.trans ht'.1,ht'.2⟩)))))
  change progress (range K.curve) (secant K) z 0 = progress (range K.curve) (secant K) z r at g
  rw [progress_zero] at g
  exact h.ne g

end
end Tame.Ray

end
