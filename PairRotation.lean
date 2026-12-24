module

public import PairSpace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PairArc
open Set Filter Topology
noncomputable section

def band (r d : ℝ) := max 0 (2*r-d) / r

def turn (r θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((θ * band r ‖z‖ : ℝ) : ℂ) * Complex.I) * z

private theorem radius (r θ : ℝ) (z : ℂ) : ‖turn r θ z‖ = ‖z‖ := by
  rw [turn,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

private theorem undo (r θ : ℝ) (z : ℂ) : turn r (-θ) (turn r θ z) = z := by
  rw [turn,radius,turn,neg_mul,Complex.ofReal_neg,neg_mul,← mul_assoc,← Complex.exp_add]
  simp

private theorem motion_bound (r θ : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    ‖turn r θ z - z‖ ≤ 4*r := by
  rcases le_total ‖z‖ (2*r) with h|h
  · apply (norm_sub_le _ _).trans
    rw [radius]
    linarith
  have off : band r ‖z‖ = 0 := by
    rw [band,max_eq_left (sub_nonpos.mpr h),zero_div]
  simp [turn,off,hr]

private theorem joint (r : ℝ → ℝ) (cr : Continuous r) (nn : ∀ t, 0 ≤ r t)
    (θ : Time × E → ℝ) (ct : ∀ p : Time × E, r p.2.1 ≠ 0 → ContinuousAt θ p) :
    Continuous (fun p : Time × E => turn (r p.2.1) (θ p) p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have rr : ContinuousAt (fun y : Time × E => r y.2.1) p :=
    (cr.comp continuous_snd.fst).continuousAt
  have zz : ContinuousAt (fun y : Time × E => y.2.2) p := continuous_snd.snd.continuousAt
  by_cases hr : r p.2.1 = 0
  · have goal : Tendsto
        (fun y : Time × E => turn (r y.2.1) (θ y) y.2.2 - y.2.2) (𝓝 p) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have le (y : Time × E) := motion_bound (r y.2.1) (θ y) (nn y.2.1) y.2.2
      exact squeeze_zero (fun y : Time × E => norm_nonneg (turn (r y.2.1) (θ y) y.2.2 - y.2.2)) le (by
        simpa only [hr,mul_zero] using (tendsto_const_nhds (x := (4:ℝ))).mul rr.tendsto)
    have same : turn (r p.2.1) (θ p) p.2.2 = p.2.2 := by simp [hr,turn,band]
    rw [ContinuousAt,same]
    simpa using goal.add zz.tendsto
  have cb : ContinuousAt (fun y : Time × E => band (r y.2.1) ‖y.2.2‖) p :=
    (continuousAt_const.max ((continuousAt_const.mul rr).sub zz.norm)).div rr hr
  exact ((((ct p hr).mul cb).ofReal.mul continuousAt_const).cexp).mul zz

def swing (r θ : ℝ → ℝ) (s : Time) (p : E) : E :=
  (p.1,turn (r p.1) (s.val * θ p.1) p.2)

private theorem swing_cont (r θ : ℝ → ℝ) (cr : Continuous r) (nn : ∀ t, 0 ≤ r t)
    (ht : ∀ t, r t ≠ 0 → ContinuousAt θ t) :
    Continuous (fun p : Time × E => swing r θ p.1 p.2) := by
  refine continuous_snd.fst.prodMk (joint r cr nn (fun p => p.1.val * θ p.2.1) ?_)
  intro p hp
  exact continuous_fst.subtype_val.continuousAt.mul
    ((ht _ hp).comp (f := fun z : Time × E => z.2.1) (x := p) continuous_snd.fst.continuousAt)

private theorem swing_inverse (r θ : ℝ → ℝ) (s : Time) (p : E) :
    swing r (-θ) s (swing r θ s p) = p := by simp [swing,undo]

theorem rotate (f : ℝ → ℂ) (cf : Continuous f) (θ : ℝ → ℝ)
    (ct : ∀ t, f t ≠ 0 → ContinuousAt θ t)
    (acts : ∀ t, Complex.exp ((θ t : ℂ)*Complex.I) * f t = (‖f t‖ : ℂ)) :
    Motion (curve f (fun t => -f t)) (curve (fun t => (‖f t‖ : ℂ)) (fun t => -(‖f t‖ : ℂ))) := by
  let r := fun t => ‖f t‖
  have c := swing_cont r θ cf.norm (fun _ => norm_nonneg _)
    (fun t ht => ct t (norm_ne_zero_iff.mp ht))
  have inv := swing_cont r (-θ) cf.norm (fun _ => norm_nonneg _)
    (fun t ht => (ct t (norm_ne_zero_iff.mp ht)).neg)
  have step (t : ℝ) : turn (r t) (θ t) (f t) = (‖f t‖ : ℂ) := by
    by_cases h : f t = 0
    · simp [turn,h]
    have pos := norm_pos_iff.mpr h
    have b : band (r t) ‖f t‖ = 1 := by
      unfold band r
      rw [show 2*‖f t‖ - ‖f t‖ = ‖f t‖ by ring,max_eq_right pos.le,div_self pos.ne']
    rw [turn,b,mul_one,acts]
  refine Motion.of_inverse (swing r θ) (swing r (-θ)) c inv (swing_inverse r θ)
    (by simpa only [neg_neg] using! swing_inverse r (-θ)) ?_ ?_
  · intro p
    simp [swing,turn]
  have opposite (t) : turn (r t) (θ t) (-f t) = -turn (r t) (θ t) (f t) := by simp [turn]
  apply image_curve <;> intro t <;> simp [swing,opposite,step]

end
end Tame.PairArc

end
