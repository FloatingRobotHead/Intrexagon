module

public import Intrexagon.FullPass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Real
noncomputable section

def wave (r : ℝ) := (1+Real.cos (Real.log r))/2

theorem wave_unit (r : ℝ) : wave r ∈ Icc (0:ℝ) 1 := by
  have upper := add_le_add_right (Real.cos_le_one (Real.log r)) (1:ℝ)
  exact ⟨div_nonneg (neg_le_iff_add_nonneg'.mp (Real.neg_one_le_cos _)) zero_le_two,
    (div_le_iff₀ zero_lt_two).mpr (by simpa [one_add_one_eq_two] using upper)⟩

theorem wave_log (x y : ℝ) : dist (wave x) (wave y) ≤ |Real.log x - Real.log y| := by
  rw [Real.dist_eq,wave,wave,← sub_div,add_sub_add_left_eq_sub,abs_div]
  have h := abs_cos_sub_cos_le (Real.log x) (Real.log y)
  rw [abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) one_le_two).trans h

theorem log_gap {x y : ℝ} (a : 0 < x) (b : x ≤ y) :
    x * |Real.log x - Real.log y| ≤ y-x := by
  have p := a.trans_le b
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log a b)),neg_sub,← Real.log_div p.ne' a.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos p a)) a.le
  rwa [mul_sub,mul_div_cancel₀ _ a.ne',mul_one] at h

theorem min_log_gap {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    min x y * |Real.log x - Real.log y| ≤ |x-y| := by
  rcases le_total x y with d|d
  · rw [min_eq_left d,abs_of_nonpos (sub_nonpos.mpr d),neg_sub]
    exact log_gap a d
  rw [min_eq_right d,abs_of_nonneg (sub_nonneg.mpr d),abs_sub_comm]
  exact log_gap b d

def Trim (g : ℝ → ℝ) :=
  ∀ x y, 0 < x → 0 < y → |Real.log (g x) - Real.log (g y)| ≤ |Real.log x - Real.log y|

theorem trim_low {a : ℝ} (p : 0 < a) : Trim (max a) := by
  intro x y hx hy
  rw [Real.strictMonoOn_log.monotoneOn.map_max p hx,Real.strictMonoOn_log.monotoneOn.map_max p hy]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem trim_high {a b : ℝ} (p : 0 < a) (q : 0 < b) :
    Trim (fun x => min b (max a x)) := by
  have l (x : ℝ) := Real.strictMonoOn_log.monotoneOn.map_min (a := b) (b := max a x)
    q (p.trans_le (le_max_left _ _))
  intro x y hx hy
  rw [l x,l y]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) (trim_low p x y hx hy))

theorem Trim.estimate {g : ℝ → ℝ} (h : Trim g) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    y * dist (wave (g x)) (wave (g y)) ≤ 2 * |x-y| := by
  have t : min x y * dist (wave (g x)) (wave (g y)) ≤ |x-y| := by
    rcases (le_min a b).eq_or_lt with z|p
    · rw [← z,zero_mul]
      exact abs_nonneg _
    obtain ⟨px,py⟩ := lt_min_iff.mp p
    exact (mul_le_mul_of_nonneg_left ((wave_log _ _).trans (h _ _ px py)) p.le).trans (min_log_gap px py)
  have bound : dist (wave (g x)) (wave (g y)) ≤ 1 := by
    rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨(sub_le_self _ (wave_unit _).1).trans (wave_unit _).2,
      (sub_le_self _ (wave_unit _).1).trans (wave_unit _).2⟩
  apply (mul_le_mul_of_nonneg_right (le_max_right x y) dist_nonneg).trans
  rw [two_mul]
  refine le_trans ?_ (add_le_add le_rfl t)
  rw [← sub_le_iff_le_add,← sub_mul,← max_sub_min_eq_abs,max_comm y x,min_comm y x]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (min_le_max)) bound

theorem Trim.profile {g : ℝ → ℝ} (h : Trim g) (u : Z) {e : ℝ} (edge : Edge e)
    (c : Continuous g) (p : ∀ x, 0 < g x) {a : ℝ} (pa : 0 < a)
    (lo : ∀ x, x ≤ a → wave (g x) = e) :
    Profile u e (fun z => wave (g (dist z u))) := by
  have d : Continuous (fun z => g (dist z u)) := c.comp (continuous_id.dist continuous_const)
  refine ⟨edge,?_,fun _ => wave_unit _,?_,a,pa,fun z m => le_of_not_gt fun l => m (lo _ l.le)⟩
  · exact (continuous_const.add (Real.continuous_cos.comp (d.log (fun _ => (p _).ne')))).div_const _
  intro x y
  have l := h.estimate (x := dist x u) (y := dist y u) dist_nonneg dist_nonneg
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg).trans
  exact l.trans (mul_le_mul (by norm_num) (abs_dist_sub_le _ _ _) (abs_nonneg _) (by norm_num))

structure Barriers (e : ℝ) where
  r : ℕ → ℝ
  edge : Edge e
  pos : ∀ n, 0 < r n
  anti : StrictAnti r
  zero : Tendsto r atTop (𝓝 0)
  stop : ∀ n, wave (r n) = e

theorem barriers {e : ℝ} (edge : Edge e) : Nonempty (Barriers e) := by
  obtain ⟨a,ha⟩ : ∃ a, (1+Real.cos a)/2 = e := by
    rcases edge with rfl|rfl
    · exact ⟨Real.pi,by simp⟩
    exact ⟨0,by norm_num⟩
  let r (n : ℕ) := Real.exp (a - n*(2*Real.pi))
  have w : 0 < 2*Real.pi := by positivity
  refine ⟨r,edge,fun _ => Real.exp_pos _,?_,?_,?_⟩
  · intro i j ij
    exact Real.exp_lt_exp.mpr (sub_lt_sub_left
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ij) w) _)
  · apply Real.tendsto_exp_atBot.comp
    simpa only [sub_eq_add_neg,Function.comp_def] using tendsto_atBot_add_const_left atTop a
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const w))
  intro n
  unfold r
  rw [wave,Real.log_exp,Real.cos_sub_nat_mul_two_pi,ha]

end
end Tame.Flow

end
