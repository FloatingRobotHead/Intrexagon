module

public import WeakSakuma

@[expose] public section
namespace Tame.Turnover
open Function
noncomputable section
variable {k h : ℝ}

def clip (k h t : ℝ) := max (t-h) (min (t+h) (k*t))

theorem clip_back (p : 0 < k) (n : 0 ≤ h) (t : ℝ) : clip k⁻¹ h (clip k h t) = t := by
  by_cases a : k*t ≤ t-h
  · rw [show clip k h t = t-h from max_eq_left ((min_le_right _ _).trans a),clip]
    rw [min_eq_left (by rw [sub_add_cancel,le_inv_mul_iff₀ p]; exact a),sub_add_cancel,
      max_eq_right ((sub_le_self _ n).trans (sub_le_self _ n))]
  by_cases b : t+h ≤ k*t
  · have e : clip k h t = t+h := by
      rw [clip,min_eq_left b,max_eq_right ((sub_le_self _ n).trans (le_add_of_nonneg_right n))]
    rw [e,clip,add_sub_cancel_right,max_eq_left]
    exact (min_le_right _ _).trans ((inv_mul_le_iff₀ p).mpr b)
  rw [show clip k h t = k*t from by
    rw [clip,min_eq_right (le_of_not_ge b),max_eq_right (le_of_not_ge a)]]
  rw [clip,inv_mul_cancel_left₀ p.ne',min_eq_right (sub_le_iff_le_add.mp (not_le.mp a).le),
    max_eq_right (sub_le_iff_le_add.mpr (not_le.mp b).le)]

theorem clip_strict (p : 0 < k) (h : ℝ) : StrictMono (clip k h) :=
  fun _ _ m => max_lt_max (sub_lt_sub_right m _) (min_lt_min (add_lt_add_left m _)
    (mul_lt_mul_of_pos_left m p))

theorem clip_mono (p : 0 < k) (h : ℝ) : Monotone (clip k h) :=
  (clip_strict p h).monotone

theorem clip_abs (p : 0 < k) (n : 0 ≤ h) (t : ℝ) : |clip k h t| = clip k h |t| := by
  have odd : clip k h (-t) = -clip k h t := by
    rw [clip,clip,← min_neg_neg,← max_neg_neg,mul_neg,
      max_min_distrib_left,max_eq_right ((sub_le_self _ n).trans (le_add_of_nonneg_right n)),
      neg_add_eq_sub,neg_sub,neg_add,← sub_eq_add_neg]
  rw [abs_eq_max_neg,← odd,← (clip_mono p h).map_max,abs_eq_max_neg]

def pairClip (k h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (clip k h x.1,clip k h x.2)

theorem pairClip_norm (p : 0 < k) (n : 0 ≤ h) (x : ℝ × ℝ) :
    ‖pairClip k h x‖ = clip k h ‖x‖ := by
  simp only [pairClip,Prod.norm_def,Real.norm_eq_abs,clip_abs p n,(clip_mono p h).map_max]

theorem pairClip_back (p : 0 < k) (n : 0 ≤ h) (x : ℝ × ℝ) :
    pairClip k⁻¹ h (pairClip k h x) = x :=
  Prod.ext (clip_back p n _) (clip_back p n _)

end
end Tame.Turnover

namespace WeakSakuma
open Function Tame.Turnover
noncomputable section

def annDir (x : ℝ × ℝ) := pairClip 2 (1-‖x‖) x

theorem annDir_cont : Continuous annDir := by unfold annDir pairClip clip; fun_prop

theorem annDir_inj {x y : ℝ × ℝ} (e : ‖x‖ = ‖y‖) (h : annDir x = annDir y) : x = y := by
  rw [annDir,annDir,e] at h
  have i := (clip_strict (k:=2) zero_lt_two (1-‖y‖)).injective
  exact Prod.ext (i (Prod.mk.inj h).1) (i (Prod.mk.inj h).2)

theorem ann_boundary {r : ℝ} (a : 1/2 ≤ r) (b : r ≤ 1) : clip 2 (1-r) r = 1 := by
  rw [clip,add_sub_cancel,min_eq_left ((div_le_iff₀' zero_lt_two).mp a),
    max_eq_right ((sub_le_self _ (sub_nonneg.mpr b)).trans b)]

theorem annDir_norm {x : ℝ × ℝ} (a : 1/2 ≤ ‖x‖) (b : ‖x‖ ≤ 1) : ‖annDir x‖ = 1 :=
  (pairClip_norm zero_lt_two (sub_nonneg.mpr b) x).trans (ann_boundary a b)

theorem ann_small {x : ℝ × ℝ} (h : ‖x‖ ≤ 1/2) : annDir x = (2:ℝ) • x := by
  have d : ‖x‖ ≤ 1-‖x‖ := le_sub_iff_add_le.mpr (by
    rw [← two_mul]; exact (le_div_iff₀' zero_lt_two).mp h)
  have q {t : ℝ} (l : ‖t‖ ≤ ‖x‖) : clip 2 (1-‖x‖) t = 2*t := by
    obtain ⟨a,b⟩ := abs_le.mp ((Real.norm_eq_abs t ▸ l).trans d)
    rw [clip,two_mul,min_eq_right (add_le_add_right b _),sub_eq_add_neg,
      max_eq_right (add_le_add_right a _)]
  exact Prod.ext (q (norm_fst_le x)) (q (norm_snd_le x))

theorem annDir_half {x : ℝ × ℝ} (h : ‖x‖ = 1/2) : annDir x = (2:ℝ) • x := ann_small h.le

theorem annDir_one {x : ℝ × ℝ} (h : ‖x‖ = 1) : annDir x = x := by
  simp [annDir,pairClip,h,clip]

end
end WeakSakuma
end
