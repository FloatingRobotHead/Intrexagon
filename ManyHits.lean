module

public import ManySeparator
public import WindingTransfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Metric
noncomputable section

def HitsAt (K : Knot) (ι : Type) (ρ τ σ : ℝ) : Prop :=
  ∀ R : Base τ × (ι → Time) → ℝ → Space, Continuous R.uncurry →
  (∀ d u, R (topEdge d,u) = R (bottom d,u)) →
  (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) →
  ∀ F : ι → Base τ × (ι → Time) → ℝ, (∀ i, Continuous (F i)) →
  (∀ i d u, F i (topEdge d,u) = F i (bottom d,u)) →
  (∀ i p, p.2 i = 0 → F i p < 0) → (∀ i p, p.2 i = 1 → 0 < F i p) →
  ∃ (p : Base τ × (ι → Time)) (a b : Time) (r s : ℝ),
    (∀ i, F i p = 0) ∧ (p.1,a) ∈ red τ ∧ (p.1,b) ∈ blue τ ∧
    r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
    R p r = travel K (p.1,a) ∧ R p s = travel K (p.1,b) ∧
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s

def ManyHits (K : Knot) (ι : Type) [Fintype ι] : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ ∃ τ σ : ℝ, Margins K ρ τ σ ∧ HitsAt K ι ρ τ σ

variable {ι : Type} [Fintype ι]
variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}
variable {R : Base τ × (ι → Time) → ℝ → Space}

theorem many_escapes_of_no_overlap (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (ef : ∀ d, f (topEdge d) = f (bottom d))
    (cR : Continuous R.uncurry) (eR : ∀ d u, R (topEdge d,u) = R (bottom d,u))
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ)
    (F : ι → Base τ × (ι → Time) → ℝ) (cF : ∀ i, Continuous (F i))
    (eF : ∀ i d u, F i (topEdge d,u) = F i (bottom d,u))
    (neg : ∀ i p, p.2 i = 0 → F i p < 0) (pos : ∀ i p, p.2 i = 1 → 0 < F i p)
    (dis : ¬ ∃ p, p ∈ marks K (red τ) R f ∩ marks K (blue τ) R f ∧ ∀ i, F i p = 0) :
    Winding.Total (RayEscape K ρ) 1 := by
  have width : 0 ≤ 1-2*τ := by linarith [m.tau_small]
  let height (y : Time) : Icc τ (1-τ) := ⟨τ+(1-2*τ)*y.val,
    le_add_of_nonneg_right (mul_nonneg width y.property.1),
    by linarith [mul_le_of_le_one_right width y.property.2]⟩
  have ch : Continuous height :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let base (p : Sq ι) : Base τ × (ι → Time) := ((p.1,height p.2.1),p.2.2)
  have cb : Continuous base :=
    (continuous_fst.prodMk (ch.comp continuous_snd.fst)).prodMk continuous_snd.snd
  let A := base ⁻¹' marks K (blue τ) R f ∪ {p : Sq ι | p.2.1 = 0}
  let B := base ⁻¹' marks K (red τ) R f ∪ {p : Sq ι | p.2.1 = 1}
  have ha : IsClosed A := ((marks_closed K blue_closed hf cR).preimage cb).union
    (isClosed_eq continuous_snd.fst continuous_const)
  have hb : IsClosed B := ((marks_closed K red_closed hf cR).preimage cb).union
    (isClosed_eq continuous_snd.fst continuous_const)
  have per (u : ι → Time) (d) : slice R u (topEdge d) = slice R u (bottom d) := eR d u
  have sa : Seam A := fun y => or_congr
    (marked_periodic K ef (per y.2) (C := blue τ) (height y.1) (fun _ => Iff.rfl)) Iff.rfl
  have sb : Seam B := fun y => or_congr
    (marked_periodic K ef (per y.2) (C := red τ) (height y.1) (fun _ => Iff.rfl)) Iff.rfl
  have hd : ∀ p ∈ A ∩ B, ¬ ∀ i, F i (base p) = 0 := by
    rintro p ⟨blueHit|lo,redHit|hi⟩ zeros
    · exact dis ⟨base p,⟨redHit,blueHit⟩,zeros⟩
    · change p.2.1 = 1 at hi
      obtain ⟨_,_,a,ha,_⟩ := (marked_iff K (C := blue τ) (R := slice R p.2.2)
        (f := f) (z := (base p).1)).mp blueHit
      have htop : (base p).1.2.val = 1 - τ := by simp [base,height,hi]; ring
      change (base p).1.2.val + 2*τ ≤ a.val ∧ a.val + 2*τ ≤ 1 at ha
      linarith [m.tau_pos]
    · change p.2.1 = 0 at lo
      obtain ⟨_,_,a,ha,_⟩ := (marked_iff K (C := red τ) (R := slice R p.2.2)
        (f := f) (z := (base p).1)).mp redHit
      have hbot : (base p).1.2.val = τ := by simp [base,height,lo]
      change 2*τ ≤ a.val ∧ a.val + 2*τ ≤ (base p).1.2.val at ha
      linarith [m.tau_pos]
    · exact zero_ne_one ((show p.2.1 = 0 from lo).symm.trans hi)
  obtain ⟨ns,paths,one⟩ := many_separator ha hb sa sb (fun _ _ => Or.inr rfl)
    (fun _ _ => Or.inr rfl) (fun i p => F i (base p)) (fun i => (cF i).comp cb)
    (fun i y => (eF i (height y.1) y.2).symm) (fun i p => neg i (base p))
    (fun i p => pos i (base p)) hd
  refine ⟨ns,?_,one⟩
  intro n hn
  obtain ⟨p,γ,hγ⟩ := paths n hn
  let a (t : Time) := (γ t).1
  let d (t : Time) := height (γ t).2.1
  let v (t : Time) := (γ t).2.2
  have ea : a 1 = a 0 + n := by unfold a; erw [γ.target,γ.source]; rfl
  have ed : d 1 = d 0 := by unfold d; erw [γ.target,γ.source]; rfl
  have ev : v 1 = v 0 := by unfold v; erw [γ.target,γ.source]; rfl
  apply rayEscape_of_path K m hs hf ef cR eR hclose γ.continuous.fst
    (ch.comp γ.continuous.snd.fst) γ.continuous.snd.snd ea ed ev
  intro x hit
  exact hγ x (hit.elim (fun r => Or.inr (Or.inl r)) (fun b => Or.inl (Or.inl b)))

end
end Tame.Ray.Box

end
