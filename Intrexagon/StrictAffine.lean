module

public import Intrexagon.StrictLinear
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section
variable {v : Fin 6 → Space}

def encode : (ℝ × Space) ≃ₗ[ℝ] Row :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearEquiv).trans
      (Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ))

def decode : Row →ₗ[ℝ] (ℝ × Space) := encode.symm.toLinearMap

theorem decode_row (p : Space) : decode (affineRow p) = (1,p) := by
  refine Prod.ext rfl (PiLp.ext ?_)
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨rfl,rfl,rfl⟩

def homogenize (E : Space ≃ᵃ[ℝ] Space) : (ℝ × Space) →ₗ[ℝ] (ℝ × Space) :=
  let weight := LinearMap.fst ℝ ℝ Space
  weight.prod (E.linear.toLinearMap.comp (LinearMap.snd ℝ ℝ Space) + weight.smulRight (E 0))

theorem homogeneous (E : Space ≃ᵃ[ℝ] Space) (x : Space) :
    homogenize E (1,x) = (1,E x) := by
  refine Prod.ext rfl ?_
  change E.linear x + (1:ℝ) • E 0 = E x
  simpa using (E.map_vadd (0:Space) x).symm

theorem Test.affine (h : Test (ordinary v)) (E : Space ≃ᵃ[ℝ] Space) :
    Test (ordinary (E ∘ v)) := by
  refine h.pull (encode.toLinearMap.comp ((homogenize E.symm).comp decode)) (fun _ => 1) (fun _ => one_pos) ?_
  intro i
  simp only [one_smul,ordinary,Function.comp_apply,LinearMap.comp_apply,decode_row,homogeneous,
    AffineEquiv.symm_apply_apply]
  exact encode.symm_apply_eq.mp (decode_row _)

theorem Certified.affine (h : Certified v) (E : Space ≃ᵃ[ℝ] Space) : Certified (E ∘ v) := by
  rcases h with t|t
  · exact Or.inl (t.affine E)
  exact Or.inr (t.affine E)

end
end Tame.Minor

end
