module

public import Tame.ColumnCriterion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section

abbrev Hom := (ℝ × Space) →ₗ[ℝ] Row

def recenter (P : Space) : Row →ₗ[ℝ] (ℝ × Space) :=
  (homogenize (AffineEquiv.vaddConst ℝ P).symm).comp decode

theorem recenter_row (P x : Space) : recenter P (affineRow x) = (1,x-P) := by
  rw [recenter,LinearMap.comp_apply,decode_row,homogeneous]
  rfl

theorem Test.projective {R : Rows} {v : Fin 6 → Space} (h : Test R) (P : Space)
    (F : Hom) (w : Fin 6 → ℝ) (pos : ∀ i, 0 < w i)
    (e : ∀ i, R i = F (w i,w i • (v i-P))) : Certified v := by
  refine Or.inl (h.pull (F.comp (recenter P)) w pos ?_)
  intro i
  simp only [e i,ordinary,Function.comp_apply,LinearMap.comp_apply,recenter_row,← map_smul,
    Prod.smul_mk,smul_eq_mul,mul_one]

end
end Tame.Minor

end
