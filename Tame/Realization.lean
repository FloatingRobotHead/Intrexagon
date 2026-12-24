module

public import Intrexagon.StrictAffine
public import Intrexagon.StrictOrder
public import Mathlib.Tactic.LinearCombination
public import Tame.Affine

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Realization
open Set Filter Topology
noncomputable section

def affineHeight (F : Space →ᵃ[ℝ] ℝ) (n : Space) : Space →ᵃ[ℝ] Space :=
  AffineMap.id ℝ _ + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight n).toAffineMap.comp F

theorem height_bij {F : Space →ᵃ[ℝ] ℝ} {n : Space} (h : 1 + F.linear n ≠ 0) :
    Function.Bijective (affineHeight F n) := by
  apply (affineHeight F n).linear_bijective_iff.mp
  suffices k : Function.Injective (affineHeight F n).linear from ⟨k,LinearMap.injective_iff_surjective.mp k⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x e
  change x + (F.linear x) • n = 0 at e
  have a := congrArg F.linear e
  rw [map_add,map_smul,smul_eq_mul,map_zero] at a
  have z : F.linear x = 0 := (mul_eq_zero.mp (show F.linear x * (1 + F.linear n) = 0 by
    rw [mul_add,mul_one]; exact a)).resolve_right h
  simpa [z] using e

def scale (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (r : ℝ) : Space →ᵃ[ℝ] Space :=
  affineHeight ((r-1) • (H.toAffineMap - AffineMap.const ℝ Space a)) n

def dilation (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (hn : H n = 1)
    (r : ℝ) (hr : r ≠ 0) : Space ≃ᵃ[ℝ] Space :=
  AffineEquiv.ofBijective (φ := scale H a n r) (height_bij (by
    change 1 + (r-1) * (H n - 0) ≠ 0
    simpa [hn] using hr))

theorem realize_one {g : ℝ → ℝ} (cg : Continuous g) {t z : ℝ} (gt : g t = 0)
    (sign : z ≠ 0 → ∃ᶠ s in 𝓝 t, 0 < g s * z)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s, dist s t < ε ∧ g s = r * z := by
  by_cases hz : z = 0
  · exact Eventually.of_forall fun r => ⟨t, by simpa, by simp [gt,hz]⟩
  obtain ⟨s, hs, hball⟩ := ((sign hz).and_eventually
    (Metric.ball_mem_nhds t he)).exists
  have c : Continuous (fun x => g x * z) := cg.mul continuous_const
  have l : ∀ᶠ r in 𝓝 (0 : ℝ), r * z * z < g s * z :=
    (show Continuous (fun r : ℝ => r*z*z) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using hs)
  filter_upwards [l.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr'
  have hr0 : 0 < r := hr'
  have lo : g t * z ≤ r * z * z := by
    rw [gt,zero_mul,mul_assoc]
    exact mul_nonneg hr0.le (mul_self_nonneg z)
  obtain ⟨x,hx,e⟩ := (convex_ball t ε).isPreconnected.intermediate_value
      (Metric.mem_ball_self he) hball c.continuousOn (show r*z*z ∈ Icc _ _ from ⟨lo,hr.le⟩)
  exact ⟨x,hx,mul_right_cancel₀ hz e⟩

theorem realize_near {n : ℕ} {g : ℝ → ℝ} {t z : Fin n → ℝ} {P : (Fin n → ℝ) → Prop}
    (cg : Continuous g) (gt : ∀ i, g (t i) = 0)
    (signs : ∀ i, z i ≠ 0 → ∃ᶠ s in 𝓝 (t i), 0 < g s * z i)
    (good : ∀ᶠ u in 𝓝 t, P u) :
    ∃ r : ℝ, 0 < r ∧ ∃ u, P u ∧ ∀ i, g (u i) = r * z i := by
  obtain ⟨ε,he,within⟩ := Metric.eventually_nhds_iff.mp good
  have joint : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∃ s, dist s (t i) < ε ∧ g s = r * z i :=
    eventually_all.mpr fun i => realize_one cg (gt i) (signs i) he
  obtain ⟨r,hr,hr'⟩ := (joint.and self_mem_nhdsWithin).exists
  have pos : 0 < r := hr'
  choose u close heights using hr
  exact ⟨r,pos,u,within ((dist_pi_lt_iff he).mpr close),heights⟩

theorem stable_times {t : Fin 6 → ℝ} (ord : StrictMono t) (span : t 5 < t 0 + 1) :
    ∀ᶠ u in 𝓝 t, StrictMono u ∧ u 5 < u 0 + 1 := by
  have all : ∀ᶠ u in 𝓝 t, ∀ i j : Fin 6, i < j → u i < u j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt (ord hij)).mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (hij h).elim
  exact (all.and ((continuous_apply 5).continuousAt.eventually_lt
    ((continuous_apply 0).add continuous_const).continuousAt span)).mono
      fun _ h => ⟨fun i j => h.1 i j,h.2⟩

theorem realize_lift (K : Knot) (t : Fin 6 → ℝ) (ord : StrictMono t) (span : t 5 < t 0 + 1)
    (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (hn : H n = 1)
    (plane : ∀ i, H (K.curve (t i)) = a) (z : Fin 6 → ℝ)
    (signs : ∀ i, z i ≠ 0 → ∃ᶠ s in 𝓝 (t i), 0 < (H (K.curve s) - a) * z i)
    (lift : Minor.Certified (fun i => K.curve (t i) + z i • n)) :
    Minor.HasCertificate K := by
  let g := fun s => H (K.curve s) - a
  have cg : Continuous g := (H.continuous_of_finiteDimensional.comp K.continuous).sub
      continuous_const
  have gt (i) : g (t i) = 0 := sub_eq_zero.mpr (plane i)
  let v := fun u : Fin 6 → ℝ => fun i => K.curve (u i) + (z i - g (u i)) • n
  have cv : Continuous v := continuous_pi fun i =>
    (K.continuous.comp (continuous_apply i)).add
      ((continuous_const.sub (cg.comp (continuous_apply i))).smul continuous_const)
  have base : Minor.Certified (v t) := by simpa only [v,gt,sub_zero] using lift
  have good : ∀ᶠ u in 𝓝 t, (StrictMono u ∧ u 5 < u 0 + 1) ∧ Minor.Certified (v u) :=
    (stable_times ord span).and (cv.continuousAt.eventually base.stable)
  obtain ⟨r,pos,u,⟨⟨increasing,width⟩,knot⟩,heights⟩ := realize_near cg gt signs good
  let E := dilation H a n hn r pos.ne'
  have eq : E ∘ (v u) = K.curve ∘ u := by
    funext i
    change (K.curve (u i) + (z i - g (u i)) • n) +
      ((r-1) * (H (K.curve (u i) + (z i - g (u i)) • n) - a)) • n = K.curve (u i)
    rw [map_add, map_smul, hn, smul_eq_mul, mul_one, add_assoc, ← add_smul]
    have h : H (K.curve (u i)) - a = r * z i := heights i
    rw [heights, show H (K.curve (u i)) = r * z i + a by linarith]
    module
  have original := knot.affine E
  rw [eq] at original
  exact Minor.of_cyclic K u increasing width original

end
end Tame.Realization

end
