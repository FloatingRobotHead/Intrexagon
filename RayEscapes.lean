module

public import Tame.BoxGaps
public import SignedWindingOne

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Metric Filter Topology
open scoped OnePoint
noncomputable section

variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}
variable {P : Type*} [TopologicalSpace P] {R : Base τ × P → ℝ → Space}

def RayEscape (ρ : ℝ) (n : ℤ) : Prop :=
  ∃ (a : Time → ℝ) (A : Time × Time → Space) (B : Time × Time → OnePoint Space),
    Continuous a ∧ a 1 = a 0 + n ∧ Continuous A ∧ Continuous B ∧
    (∀ t, A (0,t) = A (1,t)) ∧ (∀ t, B (0,t) = B (1,t)) ∧
    (∀ p, A p ∈ Tube K ρ) ∧ (∀ p, B p ∉ OnePoint.some '' range K.curve) ∧
    (∀ x, A (x,0) = K.curve (a x)) ∧ (∀ x, B (x,0) = ↑(A (x,1))) ∧
    (∀ x, B (x,1) = ∞)

variable {X : Type*} [TopologicalSpace X] {z : X → Base τ} {u : X → P}

omit [TopologicalSpace P] in

private theorem signed_escape_continuous (h : Lifted K (secant K) f z)
    (cR : Continuous (fun p : X × ℝ => R (z p.1,u p.1) p.2))
    (m : Margins K ρ τ σ)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) :
    Continuous (fun p : X × Time => escape K (slice R (u p.1)) f (z p.1) p.2) := by
  have cu : Continuous (fun p : X × ℝ => (p.1,min p.2 (lastStation K))) :=
    continuous_fst.prodMk (continuous_snd.min continuous_const)
  have co : Continuous (fun p : X × ℝ => outside K (slice R (u p.1)) (z p.1) p.2) :=
    h.cS.add ((cR.comp cu).sub (h.cS.comp cu))
  rw [continuous_iff_continuousAt]
  intro p
  have ct : Continuous (fun q : X × Time => q.2.val) := continuous_snd.subtype_val
  by_cases top : p.2.val = 1
  · rw [ContinuousAt]
    rw [show escape K (slice R (u p.1)) f (z p.1) p.2 = ∞ from if_pos top,
        OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨_,hC⟩
    obtain ⟨B,hB⟩ := (isBounded_iff_subset_closedBall (K.curve 0)).mp hC.isBounded
    let A := σ + B + diam (range K.curve)
    have near : ∀ᶠ q : X × Time in 𝓝 p, A * (1-q.2.val) < q.2.val := by
      have hA : Continuous (fun q : X × Time => A * (1-q.2.val)) :=
        continuous_const.mul (continuous_const.sub ct)
      exact hA.continuousAt.eventually_lt ct.continuousAt (by simp [top])
    filter_upwards [near] with q hq
    by_cases atEnd : q.2.val = 1
    · exact Or.inr (show escape K (slice R (u q.1)) f (z q.1) q.2 = ∞ from if_pos atEnd)
    · left
      let r := f (z q.1) + q.2.val / (1-q.2.val)
      refine ⟨outside K (slice R (u q.1)) (z q.1) r,?_,(if_neg atEnd).symm⟩
      intro hmem
      have hb : dist (outside K (slice R (u q.1)) (z q.1) r) (K.curve 0) ≤ B := hB hmem
      have hp := (hf.bounds (z q.1)).1
      have hpos : 0 < 1-q.2.val := sub_pos.mpr (q.2.property.2.lt_of_ne atEnd)
      have hr : 0 ≤ r := add_nonneg hp.le (div_nonneg q.2.property.1 hpos.le)
      have hbot := outside_bound K (R := slice R (u q.1)) m (fun y => hclose (y,u q.1)) (z q.1) hr (mem_range_self (f := K.curve) 0)
      have hup : A < q.2.val / (1-q.2.val) := (lt_div_iff₀ hpos).mpr hq
      unfold A at hup
      unfold r at hbot hb
      linarith
  · have hdiv : ContinuousAt (fun q : X × Time => q.2.val / (1-q.2.val)) p :=
      ct.continuousAt.div (continuous_const.sub ct).continuousAt (sub_ne_zero.mpr (Ne.symm top))
    have cf : ContinuousAt (fun q : X × Time => f (z q.1) + q.2.val / (1-q.2.val)) p :=
      (h.cf.comp continuous_fst).continuousAt.add hdiv
    have cout := (OnePoint.continuous_coe.comp co).continuousAt.comp
      (continuous_fst.continuousAt.prodMk_nhds cf)
    apply cout.congr
    filter_upwards [ct.continuousAt.eventually_ne top] with q hq
    exact (if_neg hq).symm

theorem rayEscape_of_path (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (ef : ∀ d, f (topEdge d) = f (bottom d))
    (cR : Continuous R.uncurry) (eR : ∀ d u, R (topEdge d,u) = R (bottom d,u))
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ)
    {a : Time → ℝ} {d : Time → Icc τ (1-τ)} {v : Time → P} {n : ℤ}
    (ha : Continuous a) (hd : Continuous d) (hv : Continuous v)
    (ea : a 1 = a 0 + n) (ed : d 1 = d 0) (ev : v 1 = v 0)
    (hu : ∀ x, (loopBase a d x,v x) ∉ marks K (red τ) R f ∪ marks K (blue τ) R f) :
    RayEscape K ρ n := by
  let z := loopBase a d
  have H := loop_lifted K m.tau_pos (secant_continuous K m.tau_pos) (secant_periodic K)
    hf.continuous ef ha hd
  have ends : z 0 = z 1 := by simp only [z,loopBase,ea,ed,wrap_add]
  have cr : Continuous (fun p : Time × ℝ => R (z p.1,v p.1) p.2) := by
    apply continuous_wrap
      (g := fun q : (Time × ℝ) × Time => R ((q.2,d q.1.1),v q.1.1) q.1.2)
      (ha.comp continuous_fst)
    · exact cR.comp (((continuous_snd.prodMk (hd.comp continuous_fst.fst)).prodMk
        (hv.comp continuous_fst.fst)).prodMk continuous_fst.snd)
    · exact fun p => congrFun (eR (d p.1) (v p.1)).symm p.2
  have ci : Continuous (fun p : Time × Time => inside K (slice R (v p.1)) f (z p.1) p.2) := by
    have ct : Continuous (fun p : Time × Time => (p.1,p.2.val * f (z p.1))) :=
      continuous_fst.prodMk (continuous_snd.subtype_val.mul (H.cf.comp continuous_fst))
    have cu : Continuous (fun p : Time × Time => p.2.val) := continuous_snd.subtype_val
    have hh := (H.cS.comp ct).add (cu.smul ((cr.comp ct).sub (H.cS.comp ct)))
    simpa only [Function.comp_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, inside, slice, z] using! hh
  have close (x : Time) : ∀ b, ∀ t ∈ Icc 0 (lastStation K),
      dist (slice R (v x) b t) (secant K b t) ≤ σ := fun b => hclose (b,v x)
  refine ⟨(fun x => a x + (d x).val), _, _, (ha.add hd.subtype_val), ?_,
    ci, (signed_escape_continuous K H cr m hf hclose), ?_, ?_,
    (fun p => inside_mem K m hf (close p.1) _ _),
    (fun p => escape_avoids K m hs hf (close p.1) (z := z p.1) (hu p.1) p.2),
    ?_, ?_, (fun _ => escape_one K _)⟩
  · simp only [ea,ed]
    ring
  · intro s
    simp only [ev,ends]
  · intro s
    simp only [ev]
    exact congrArg (fun w => escape K (slice R (v 0)) f w s) ends
  · intro x
    rw [inside_zero]
    change K.curve (Int.fract (a x) + (d x).val) = _
    rw [Int.fract,sub_add_eq_add_sub]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := a x + (d x).val) ⌊a x⌋
  · intro x
    rw [inside_one,escape_zero K hf]

end
end Tame.Ray.Box

namespace Tame.Ray.Box
open Set Metric
noncomputable section
variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}

end
end Tame.Ray.Box

end
