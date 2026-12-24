module

public import SweepTripleSample

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

theorem uniform (K : Knot) (c p μ κ R : ℝ) (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, ∀ t ∈ Icc (0 : Clock) (fun _ => 3), ∀ r ∈ Icc (0 : ℝ) R,
      ∀ e : Model.Point, |t 1 - t 0| < δ → ‖e‖ < δ →
        ‖moved K c p μ κ b (t 1 - t 0,e) (t,r) - moved K c p μ κ b 0 (t,r)‖ ≤ ε := by
  let B := Icc (0 : Clock) (fun _ => 3) ×ˢ Icc (0 : ℝ) R
  have compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have near : ∀ᶠ u : ℝ × Model.Point in 𝓝 0, ∀ b, ∀ x ∈ B,
      ‖moved K c p μ κ b u x - moved K c p μ κ b 0 x‖ ≤ ε := by
    rw [eventually_all]
    intro b
    apply compact.eventually_forall_of_forall_eventually
    intro x _
    have cv := moved_cont K c p μ κ b hc
    have ct := (cv.sub (cv.comp (continuous_const (y := 0) |>.prodMk continuous_snd))).norm
    apply Eventually.mono ((ct.tendsto (0,x)).eventually_lt_const ?_) (fun _ h => h.le)
    simpa using he
  obtain ⟨δ,pos,bound⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ,pos,fun b t ht r hr e gap err => bound (a := (t 1 - t 0,e)) ?_ b (t,r) ⟨ht,hr⟩⟩
  simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using max_lt gap err

end
end Tame.Ray.Box.ScaleArray.Sweep

end
