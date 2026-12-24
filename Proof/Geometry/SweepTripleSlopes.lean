module

public import SweepTripleArea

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

set_option maxHeartbeats 900000 in
theorem offsets (hl : 0 < l U₀) (hx : x U₀ = 0) (hg : a₀ < g₀) :
    Tendsto (fun i => (x (A i - P i) - slope l x (P i) (G i) * l (A i - P i)) / μ i)
      atTop (𝓝 (x T₀ / 4)) ∧
    Tendsto (fun i => (x (V i - P i) - slope l x (P i) (G i) * l (V i - P i)) / μ i)
      atTop (𝓝 ((3*v₀+1)/2 * x T₀)) := by
  let m (i) := slope l x (P i) (G i)
  let F (i) := x - m i • l
  let L (i) := (μ i)⁻¹ • F i
  have gl := mul_pos (sub_pos.mpr hg) hl
  have cm : Tendsto m atTop (𝓝 0) := by
    simpa only [hx,mul_zero,zero_div] using! (h.long_last x).div (h.long_last l) gl.ne'
  have eval {Y : ℕ → Space} {y : Space} (cy : Tendsto Y atTop (𝓝 y)) :
      Tendsto (fun i => F i (Y i)) atTop (𝓝 (x y)) := by
    simpa only [zero_mul,sub_zero] using!
      ((x.continuous_of_finiteDimensional.tendsto _).comp cy).sub
        (cm.mul ((l.continuous_of_finiteDimensional.tendsto _).comp cy))
  have err {X Y : ℕ → Space} (e : ∀ i, ‖X i - Y i‖ ≤ μ i ^ 2) :
      Tendsto (fun i => L i (X i - Y i)) atTop (𝓝 0) := by
    simpa only [map_smul,map_zero] using! eval (error_limit h.pos h.small e)
  have transverse : Tendsto (fun i => μ i * L i (T i)) atTop (𝓝 (x T₀)) := by
    apply (eval h.transverse).congr
    intro i
    change _ = μ i * ((μ i)⁻¹ * F i (T i))
    rw [mul_inv_cancel_left₀ (h.pos i).ne']
  let b (i) := L i (A i - P i) - μ i * L i (T i) / 4
  let d (i) := L i (U i) - 3 * (μ i * L i (T i)) / 4
  have vanishes {Y : ℕ → Space} (s : ℕ → ℝ)
      (e : ∀ i, ‖Y i - outer (A i) (U i) (T i) (μ i) (s i)‖ ≤ μ i ^ 2)
      (z : ∀ᶠ i in atTop, L i (Y i - P i) = 0) :
      Tendsto (fun i => b i + s i * d i) atTop (𝓝 0) := by
    have E := (err e).neg
    rw [neg_zero] at E
    apply E.congr'
    filter_upwards [z] with i hi
    rw [← show L i (outer (A i) (U i) (T i) (μ i) (s i) - P i) = b i + s i * d i from
      outer_affine .., ← sub_add_sub_cancel (outer ..) (Y i) (P i), map_add,hi,add_zero,← map_neg,neg_sub]
  have e₁ := vanishes a (fun i => (h.approx i).first) (Eventually.of_forall fun i => by
    rw [sub_self,map_zero])
  have e₂ := vanishes g (fun i => (h.approx i).last) (by
    filter_upwards [(h.long_last l).eventually_const_lt gl] with i hi
    change (μ i)⁻¹ * (x (G i - P i) - x (G i - P i) / l (G i - P i) * l (G i - P i)) = 0
    rw [div_mul_cancel₀ _ hi.ne',sub_self,mul_zero])
  have cd : Tendsto d atTop (𝓝 0) := by
    have c := (e₂.sub e₁).div (h.last.sub h.first) (sub_pos.mpr hg).ne'
    rw [sub_zero,zero_div] at c
    apply c.congr'
    filter_upwards [(h.last.sub h.first).eventually_const_lt (sub_pos.mpr hg)] with i hi
    simp only [Pi.div_apply,add_sub_add_left_eq_sub,← sub_mul,mul_div_cancel_left₀ _ hi.ne']
  have cb : Tendsto b atTop (𝓝 0) := by
    simpa only [add_sub_cancel_right,mul_zero,sub_zero] using e₁.sub (h.first.mul cd)
  have anchor : Tendsto (fun i => L i (A i - P i)) atTop (𝓝 (x T₀ / 4)) := by
    simpa only [b,sub_add_cancel,zero_add] using cb.add (transverse.div_const 4)
  have middle : Tendsto (fun i => L i (V i - P i)) atTop (𝓝 ((3*v₀+1)/2 * x T₀)) := by
    have c := (err (fun i => (h.approx i).middle)).add
      (((((h.middle.const_mul 3).add_const 1).div_const 2).mul transverse).add (cb.add (h.middle.mul cd)))
    simp only [mul_zero,add_zero,zero_add] at c
    apply c.congr'
    apply Eventually.of_forall
    intro i
    simp only [b,d,← outer_affine,← middle_offset (L i) (A i) (U i),← map_add,sub_add_sub_cancel]
  simpa only [L,F,m,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,← div_eq_inv_mul]
    using And.intro anchor middle

theorem slope_gap_limit (hl : 0 < l U₀) (hx : x U₀ = 0) (hv : a₀ < v₀) (hg : a₀ < g₀) :
    Tendsto (fun i => (slope l x (P i) (V i) - slope l x (P i) (G i)) / μ i)
      atTop (𝓝 ((3*v₀+1)/2 * x T₀ / ((v₀-a₀) * l U₀))) := by
  have ev := mul_pos (sub_pos.mpr hv) hl
  apply ((h.offsets l x hl hx hg).2.div (h.long_middle l) ev.ne').congr'
  filter_upwards [(h.long_middle l).eventually_const_lt ev] with i pos
  change 0 < l (V i - P i) at pos
  simp only [Pi.div_apply]
  rw [div_right_comm,sub_div,mul_div_cancel_right₀ _ pos.ne']
  rfl

theorem same_side (hl : 0 < l U₀) (ha : 1 ≤ a₀) (hv : a₀ < v₀) (hg : v₀ < g₀)
    (hx : x U₀ = 0) (hd : 0 < x T₀) :
    ∀ᶠ i in atTop, l (A i - P i) < 0 ∧ 0 < l (V i - P i) ∧ l (V i - P i) < l (G i - P i) ∧
      0 < x (A i - P i) - slope l x (P i) (G i) * l (A i - P i) ∧
      slope l x (P i) (G i) < slope l x (P i) (V i) := by
  have ea := (h.anchor_long l).eventually
    (gt_mem_nhds (neg_lt_zero.mpr (mul_pos (lt_of_lt_of_le zero_lt_one ha) hl)))
  have ev := (h.long_middle l).eventually (lt_mem_nhds (mul_pos (sub_pos.mpr hv) hl))
  have eg := (h.long_last l).sub (h.long_middle l)
  have sep : 0 < (g₀-a₀)*l U₀ - (v₀-a₀)*l U₀ :=
    sub_pos.mpr (mul_lt_mul_of_pos_right (sub_lt_sub_right hg _) hl)
  have off := (h.offsets l x hl hx (hv.trans hg)).1.eventually_const_lt
    (div_pos hd (by norm_num))
  have gap := (h.slope_gap_limit l x hl hx hv (hv.trans hg)).eventually_const_lt
    (div_pos (mul_pos (by linarith) hd) (mul_pos (sub_pos.mpr hv) hl))
  filter_upwards [ea,ev,eg.eventually (lt_mem_nhds sep),off,gap] with i hi hj hk he hf
  exact ⟨hi,hj,sub_pos.mp hk,(div_pos_iff_of_pos_right (h.pos i)).mp he,
    sub_pos.mp ((div_pos_iff_of_pos_right (h.pos i)).mp hf)⟩

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep

end
