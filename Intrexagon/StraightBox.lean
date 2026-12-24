module

public import Intrexagon.ChartCriterion
public import Intrexagon.Sections

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Turn Metric Filter Topology Ray
noncomputable section
variable {K : Knot} {t : ℝ} {G : Space ≃ₜ Strip}

private theorem radius_exclusion (zero : G (K.curve t) = 0)
    {d : ℝ} (pos : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ ∀ u ∈ Icc (t+d) (t+1-d), s < ‖G (K.curve u)‖ := by
  let f := fun u => ‖G (K.curve u)‖
  have cf : Continuous f := (G.continuous.comp K.continuous).norm
  by_cases ne : (Icc (t+d) (t+1-d)).Nonempty
  · obtain ⟨x,hx,w⟩ := isCompact_Icc.exists_isMinOn ne cf.continuousOn
    have e : 0 < f x := by
      apply norm_pos_iff.mpr
      intro z
      exact knot_distinct K (show t < x by linarith [hx.1]) (by linarith [hx.2])
        (G.injective (zero.trans z.symm))
    exact ⟨f x/2,half_pos e,fun y hy => (half_lt_self e).trans_le (w hy)⟩
  exact ⟨1,zero_lt_one,fun u h => False.elim (ne ⟨u,h⟩)⟩

private theorem small_norm (zero : G (K.curve t) = 0) {ε : ℝ} (pos : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ y, ‖G y‖ < s → dist y (K.curve t) < ε := by
  obtain ⟨s,ps,f⟩ := Metric.continuousAt_iff.mp (G.symm.continuous.continuousAt (x := 0)) ε pos
  refine ⟨s,ps,fun y h => ?_⟩
  have e : G.symm 0 = K.curve t := G.symm_apply_eq.mpr zero.symm
  simpa only [e,G.symm_apply_apply] using f (show dist (G y) 0 < s by rwa [dist_zero_right])

private theorem scale_chart (G : Space ≃ₜ Strip) (h : PL.Made G) {r : ℝ} (p : 0 < r) :
    ∃ H : Space ≃ₜ Strip, PL.Made H ∧ ∀ y,
      (‖H y‖ < 1 ↔ ‖G y‖ < r) ∧ (‖H y‖ ≤ 1 ↔ ‖G y‖ ≤ r) := by
  let A := (LinearEquiv.smulOfNeZero ℝ Strip r⁻¹ (inv_ne_zero p.ne')).toContinuousLinearEquiv
  refine ⟨G.trans A.toHomeomorph,h.trans (PL.linear A).made,fun y => ?_⟩
  change (‖r⁻¹ • G y‖ < 1 ↔ _) ∧ (‖r⁻¹ • G y‖ ≤ 1 ↔ _)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_lt_iff₀ p,
    inv_mul_le_iff₀ p,mul_one]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem box_of_straight (g : PL.Made G)
    (straight : ∀ᶠ u in 𝓝 t, G (K.curve u) = (u-t,0)) : BoxAt K t := by
  intro ε pos
  have zero : G (K.curve t) = 0 := by rw [straight.self_of_nhds,sub_self]; rfl
  obtain ⟨d,pd,j⟩ := Metric.eventually_nhds_iff_ball.mp straight
  obtain ⟨s,ps,far⟩ := radius_exclusion zero pd
  obtain ⟨v,pv,near⟩ := small_norm zero pos
  obtain ⟨r,pr,small⟩ := exists_between (show 0 < min (min d s) (min v (1/2)) from
    lt_min (lt_min pd ps) (lt_min pv (by norm_num)))
  obtain ⟨⟨rd,rs⟩,rv,rh⟩ := (show (r < d ∧ r < s) ∧ r < v ∧ r < 1/2 from by
    simpa only [lt_min_iff] using small)
  have exact_height (u : ℝ) (hu : |u-t| < d) : ‖G (K.curve u)‖ = |u-t| := by
    rw [j u (by rwa [mem_ball,Real.dist_eq])]
    change max ‖u-t‖ ‖(0:Z)‖ = _
    rw [norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
  obtain ⟨H,h,w⟩ := scale_chart G g pr
  refine ⟨H,t-r,t+r,h,sub_lt_self _ pr,lt_add_of_pos_right _ pr,by linarith,
    fun y m => near y (((w y).2.mp m).trans_lt rv),?_⟩
  rintro u ⟨lo,hi⟩
  rw [(w _).1,(w _).2]
  by_cases e : u < t+d
  · rw [exact_height u (abs_lt.mpr ⟨by linarith,by linarith⟩),abs_lt,abs_le]
    constructor
    · constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    constructor
    · rintro ⟨a,b⟩
      linarith
    intro a
    constructor <;> linarith
  have outside : r < ‖G (K.curve u)‖ := by
    rcases le_or_gt u (t+1-d) with a|a
    · exact rs.trans (far _ ⟨not_lt.mp e,a⟩)
    rw [← K.periodic.sub_eq u,exact_height _ (abs_lt.mpr ⟨by linarith,by linarith⟩)]
    exact lt_abs.mpr (Or.inr (by linarith))
  have high : t+r < u := by linarith
  simp [outside.not_ge,outside.not_gt,high.not_gt,high.not_ge]

end
end Tame.View

end
