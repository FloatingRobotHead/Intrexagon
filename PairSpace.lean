module

public import Tame.Stability
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PairArc
open Set
noncomputable section

abbrev E := ℝ × ℂ

def Motion (S T : Set E) : Prop :=
  ∃ H : Time → E ≃ₜ E,
    Continuous (fun z : Time × E => H z.1 z.2) ∧
    Continuous (fun z : Time × E => (H z.1).symm z.2) ∧
    (∀ x, H 0 x = x) ∧ H 1 '' S = T

def curve (f g : ℝ → ℂ) :=
  {z : E | z.1 ∈ Icc (-1:ℝ) 1 ∧ (z.2 = f z.1 ∨ z.2 = g z.1)}

theorem Motion.of_inverse {S T : Set E} (F G : Time → E → E)
    (cf : Continuous fun z : Time × E => F z.1 z.2)
    (cg : Continuous fun z : Time × E => G z.1 z.2)
    (left : ∀ t x, G t (F t x) = x) (right : ∀ t x, F t (G t x) = x)
    (start : ∀ x, F 0 x = x) (finish : F 1 '' S = T) : Motion S T :=
  ⟨fun t => {
      toFun := F t
      invFun := G t
      left_inv := left t
      right_inv := right t
      continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) },
    cf,cg,start,finish⟩

theorem image_curve {f g u v : ℝ → ℂ} {H : E → E}
    (first : ∀ t, H (t,f t) = (t,u t)) (second : ∀ t, H (t,g t) = (t,v t)) :
    H '' curve f g = curve u v := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    change z = f t ∨ z = g t at hz
    rcases hz with rfl|rfl
    · exact (first t).symm ▸ (show (t,u t) ∈ curve u v from ⟨ht,.inl rfl⟩)
    exact (second t).symm ▸ (show (t,v t) ∈ curve u v from ⟨ht,.inr rfl⟩)
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change z = u t ∨ z = v t at hz
  rcases hz with rfl|rfl
  · exact ⟨(t,f t),⟨ht,.inl rfl⟩,first t⟩
  exact ⟨(t,g t),⟨ht,.inr rfl⟩,second t⟩

theorem Motion.trans {S T U : Set E} (h : Motion S T) (k : Motion T U) : Motion S U := by
  obtain ⟨F,hf,hi,h₀,h₁⟩ := h
  obtain ⟨G,hg,hj,g₀,g₁⟩ := k
  refine ⟨fun t => (F t).trans (G t), hg.comp (continuous_fst.prodMk hf),
    hi.comp (continuous_fst.prodMk hj), ?_, ?_⟩
  · intro x
    exact (congrArg _ (h₀ x)).trans (g₀ x)
  change ((G 1) ∘ (F 1)) '' S = U
  rw [image_comp,h₁,g₁]

end
end Tame.PairArc

end
