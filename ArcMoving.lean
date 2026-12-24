module

public import ArcReplacement
public import ArcLate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc
open Set Filter Topology

theorem moving_axes {K : Knot} {u v₀ : ℝ} {v : ℕ → ℝ} {F₀ X₀ : Space →L[ℝ] ℝ}
    (cv : Tendsto v atTop (𝓝 v₀)) (fv : F₀ (K.curve v₀ - K.curve u) = 1)
    (xv : X₀ (K.curve v₀ - K.curve u) = 0) :
    let F := fun i => (F₀ (K.curve (v i) - K.curve u))⁻¹ • F₀
    let X := fun i => X₀ - X₀ (K.curve (v i) - K.curve u) • F i
    Tendsto F atTop (𝓝 F₀) ∧ Tendsto X atTop (𝓝 X₀) ∧
      ∀ᶠ i in atTop, F i (K.curve (v i)-K.curve u) = 1 ∧ X i (K.curve (v i)-K.curve u) = 0 := by
  intro F X
  let P := fun i => K.curve (v i) - K.curve u
  have cp : Tendsto P atTop (𝓝 (K.curve v₀ - K.curve u)) :=
    ((K.continuous.tendsto _).comp cv).sub_const _
  have f : Tendsto (fun i => F₀ (P i)) atTop (𝓝 1) := by
    rw [← fv]
    exact (F₀.continuous.tendsto _).comp cp
  have x : Tendsto (fun i => X₀ (P i)) atTop (𝓝 0) := by
    rw [← xv]
    exact (X₀.continuous.tendsto _).comp cp
  have cF : Tendsto F atTop (𝓝 F₀) := by
    have k : Tendsto (fun _ : ℕ => F₀) atTop (𝓝 F₀) := tendsto_const_nhds
    simpa only [inv_one,one_smul] using (f.inv₀ one_ne_zero).smul k
  have cX : Tendsto X atTop (𝓝 X₀) := by
    have k : Tendsto (fun _ : ℕ => X₀) atTop (𝓝 X₀) := tendsto_const_nhds
    simpa only [zero_smul,sub_zero] using k.sub (x.smul cF)
  refine ⟨cF,cX,?_⟩
  filter_upwards [f.eventually_ne one_ne_zero] with i hi
  have f1 : F i (P i) = 1 := inv_mul_cancel₀ hi
  change F i (P i) = 1 ∧ X₀ (P i) - X₀ (P i) * F i (P i) = 0
  simp only [f1,mul_one,sub_self,and_self]

end Tame.Arc

end
