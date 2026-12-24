module

public import Tame.Model
public import Tame.Statement
public import Mathlib.Tactic.Module

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
noncomputable section

def outer (A U T : Space) (μ s : ℝ) := A + s • U - Model.ξ μ s • T

def innerHit (A U T : Space) (μ s : ℝ) := A + s • U + Model.ξ μ s • T

def slope (l x : Space →ₗ[ℝ] ℝ) (P G : Space) := x (G-P) / l (G-P)

theorem outer_affine (L : Space →ₗ[ℝ] ℝ) (A U T P : Space) (μ s : ℝ) :
    L (outer A U T μ s - P) =
      (L (A-P) - μ * L T / 4) + s * (L U - 3 * (μ * L T) / 4) := by
  simp only [outer,Model.ξ,map_sub,map_add,map_smul,smul_eq_mul]
  ring

theorem middle_offset (L : Space →ₗ[ℝ] ℝ) (A U T : Space) (μ s : ℝ) :
    L (innerHit A U T μ s - outer A U T μ s) = (3*s+1)/2 * (μ * L T) := by
  simp only [innerHit,outer,Model.ξ,map_sub,map_add,map_smul,smul_eq_mul]
  ring

end
end Tame.Ray.Box.ScaleArray.Sweep

end
