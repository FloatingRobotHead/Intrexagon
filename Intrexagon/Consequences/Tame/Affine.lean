module

public import Intrexagon.Consequences.Tame.Stability
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace IndependentIntrexagon.AffineHexagon
open Matrix Set
noncomputable def mirrorPoint (m : Bool) (p : Space) : Space := !₂[p 0,p 1,if m then -p 2 else p 2]

theorem mirror_cont (m : Bool) : Continuous (mirrorPoint m) := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi; intro i
  fin_cases i <;> cases m <;> simp <;> fun_prop

noncomputable def mirrorHomeomorph (m : Bool) : Space ≃ₜ Space where
  toFun := mirrorPoint m
  invFun := mirrorPoint m
  left_inv x := by ext i; fin_cases i <;> cases m <;> simp [mirrorPoint]
  right_inv x := by ext i; fin_cases i <;> cases m <;> simp [mirrorPoint]
  continuous_toFun := mirror_cont m
  continuous_invFun := mirror_cont m

theorem mirror_torus (m n : Bool) :
    mirrorPoint m '' torusTrefoil n=torusTrefoil (xor m n) := by
  rw [torusTrefoil,←Set.range_comp,torusTrefoil]
  apply congrArg range; funext t; ext i
  fin_cases i <;> cases m <;> cases n <;> simp [mirrorPoint]

end IndependentIntrexagon.AffineHexagon
namespace IndependentIntrexagon
open Set
theorem affine_formula (E : Space ≃ᵃ[ℝ] Space) (x : Space) :
    E x = E.linear x + E 0 := by
  simpa using E.map_vadd' (0 : Space) x

end IndependentIntrexagon

end
