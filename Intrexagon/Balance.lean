module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Vertical
open Filter Topology Set
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem continuous_crossing {g : X → ℝ} {F : X → ℝ → ℝ}
    (c : Continuous F.uncurry) (cg : Continuous g) (mono : ∀ x, Monotone (F x))
    (bounds : ∀ x, ∃ a b, F x a ≤ g x ∧ g x ≤ F x b)
    (single : ∀ x s t, F x s = g x → F x t = g x → s < t → False) :
    ∃ r : X → ℝ, Continuous r ∧ ∀ x t, F x t = g x ↔ t = r x := by
  have hit (x) : ∃ t, F x t = g x := by
    obtain ⟨a,b,lo,hi⟩ := bounds x
    exact intermediate_value_univ a b (c.uncurry_left x) (show g x ∈ Icc _ _ from ⟨lo,hi⟩)
  choose r hr using hit
  have eq (x t) : F x t = g x ↔ t = r x := by
    refine ⟨fun h => ?_,by rintro rfl; exact hr x⟩
    exact le_antisymm (le_of_not_gt (single x _ _ (hr x) h)) (le_of_not_gt (single x _ _ h (hr x)))
  have z (x) := (eq x (r x)).mpr rfl
  refine ⟨r,continuous_iff_continuousAt.mpr ?_,eq⟩
  intro x
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro s lt
    have neg : F x s < g x := lt_of_le_of_ne ((mono x lt.le).trans_eq (z x))
      (fun e => lt.ne ((eq x s).mp e))
    filter_upwards [(c.comp (Continuous.prodMk_left s)).continuousAt.eventually_lt cg.continuousAt neg] with y hy
    exact lt_of_not_ge fun le => hy.not_ge ((z y).symm.trans_le (mono y le))
  · intro s gt
    have pos : g x < F x s := lt_of_le_of_ne ((z x).symm.trans_le (mono x gt.le))
      (fun e => gt.ne ((eq x s).mp e.symm).symm)
    filter_upwards [cg.continuousAt.eventually_lt (c.comp (Continuous.prodMk_left s)).continuousAt pos] with y hy
    exact lt_of_not_ge fun le => hy.not_ge ((mono y le).trans_eq (z y))

def Balance (a b : X → ℝ → ℝ) (x : X) (r : ℝ) : Prop :=
  Real.exp r * a x r = b x r

structure Prices (a b : X → ℝ → ℝ) : Prop where
  ca : Continuous a.uncurry
  cb : Continuous b.uncurry
  pa : ∀ x r, 0 ≤ a x r
  pb : ∀ x r, 0 ≤ b x r
  inc : ∀ x, Monotone (a x)
  dec : ∀ x, Antitone (b x)
  distinct : ∀ x r s, r < s → a x s = 0 → b x r = 0 → False
  high : ∀ x R, ∃ s, 0 ≤ s ∧ R ≤ a x s
  low : ∀ x R, ∃ r, r ≤ 0 ∧ R ≤ b x r

namespace Prices
variable {a b : X → ℝ → ℝ}

private theorem unique (h : Prices a b) (x : X) {r s : ℝ}
    (br : Balance a b x r) (bs : Balance a b x s) (rs : r < s) : False := by
  by_cases z : a x s = 0
  · apply h.distinct x r s rs z
    have ar : a x r = 0 := le_antisymm ((h.inc x rs.le).trans_eq z) (h.pa _ _)
    rw [← br,ar,mul_zero]
  have lt := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr rs) (lt_of_le_of_ne (h.pa x s) (Ne.symm z))
  have absurd := ((mul_le_mul_of_nonneg_left (h.inc x rs.le) (Real.exp_pos r).le).trans_lt lt)
  rw [br,bs] at absurd
  exact absurd.not_ge (h.dec x rs.le)

theorem solve (h : Prices a b) :
    ∃ r : X → ℝ, Continuous r ∧ ∀ x s, Balance a b x s ↔ s = r x := by
  let F (x : X) (s : ℝ) := Real.exp s * a x s - b x s
  have c : Continuous F.uncurry := ((Real.continuous_exp.comp continuous_snd).mul h.ca).sub h.cb
  have mono (x : X) : Monotone (F x) := fun s t st =>
    sub_le_sub (mul_le_mul (Real.exp_le_exp.mpr st) (h.inc x st) (h.pa _ _) (Real.exp_pos _).le)
      (h.dec x st)
  have bounds (x) : ∃ r s, F x r ≤ 0 ∧ 0 ≤ F x s := by
    obtain ⟨r,hr,lo⟩ := h.low x (a x 0)
    obtain ⟨s,hs,hi⟩ := h.high x (b x 0)
    have left : F x r ≤ 0 := sub_nonpos.mpr <|
      (mul_le_of_le_one_left (h.pa _ _) (Real.exp_le_one_iff.mpr hr)).trans
        ((h.inc x hr).trans lo)
    have right : 0 ≤ F x s := sub_nonneg.mpr <|
      (h.dec x hs).trans (hi.trans (le_mul_of_one_le_left (h.pa _ _) (Real.one_le_exp hs)))
    exact ⟨r,s,left,right⟩
  obtain ⟨r,cr,e⟩ := continuous_crossing c continuous_const mono bounds
    (fun x s t a b => h.unique x (sub_eq_zero.mp a) (sub_eq_zero.mp b))
  exact ⟨r,cr,fun x s => sub_eq_zero.symm.trans (e x s)⟩

end Prices
end
end Tame.Vertical

end
