module

public import SweepTripleSlopes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

namespace Converges
variable {A U T P V G : ℕ → Space} {μ a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}
  (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
  (l x : Space →ₗ[ℝ] ℝ)
include h

theorem straight_limit (hl : 0 < l U₀) (hx : x U₀ = 0) (ha : 1 ≤ a₀) (hg : a₀ < g₀)
    (axis : ∀ᶠ i in atTop, x (A i - P i) = 0) :
    Tendsto (fun i => slope l x (P i) (G i) / μ i) atTop
      (𝓝 (x T₀ / 4 / (a₀ * l U₀))) := by
  have pos := mul_pos (lt_of_lt_of_le zero_lt_one ha) hl
  have hh := (h.anchor_long l).neg
  rw [neg_neg] at hh
  apply (((h.offsets l x hl hx hg).1).div hh pos.ne').congr'
  filter_upwards [axis,hh.eventually_const_lt pos] with i hi neq
  change 0 < -l (A i - P i) at neq
  have ne := (neg_pos.mp neq).ne
  simp only [Pi.div_apply,hi,zero_sub]
  field_simp

theorem straight_bounds (hl : 0 < l U₀) (hx : x U₀ = 0) (ha : 1 ≤ a₀) (hv : a₀ < v₀) (hg : v₀ < g₀)
    (hd : 0 < x T₀) (axis : ∀ᶠ i in atTop, x (A i - P i) = 0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ i in atTop, c * μ i < slope l x (P i) (G i) ∧
      slope l x (P i) (G i) < slope l x (P i) (V i) ∧ slope l x (P i) (V i) < C * μ i := by
  let r := x T₀ / 4 / (a₀ * l U₀)
  let s := (3*v₀+1)/2 * x T₀ / ((v₀-a₀) * l U₀)
  have pr : 0 < r := div_pos (div_pos hd (by positivity))
    (mul_pos (lt_of_lt_of_le zero_lt_one ha) hl)
  have ps : 0 < s := div_pos (mul_pos (by linarith) hd)
    (mul_pos (sub_pos.mpr hv) hl)
  have cr := h.straight_limit l x hl hx ha (hv.trans hg) axis
  have cq : Tendsto (fun i => slope l x (P i) (V i) / μ i) atTop (𝓝 (s+r)) := by
    simpa only [← add_div,sub_add_cancel] using (h.slope_gap_limit l x hl hx hv (hv.trans hg)).add cr
  refine ⟨r/2,s+r+1,half_pos pr,by linarith,?_⟩
  filter_upwards [cr.eventually_const_lt (half_lt_self pr),
    cq.eventually_lt_const (lt_add_one (s+r)),h.same_side l x hl ha hv hg hx hd] with i lo hi side
  exact ⟨(lt_div_iff₀ (h.pos i)).mp lo,side.2.2.2.2,(div_lt_iff₀ (h.pos i)).mp hi⟩

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep

end
