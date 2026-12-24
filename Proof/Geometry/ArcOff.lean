module

public import Tame.Statement
public import Mathlib.Tactic.Module

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc

theorem off {A V Z W n : Space} {H X F : Space →ₗ[ℝ] ℝ} {y β : ℝ}
    (b1 : β < 1) (cross : (1-y) • A + y • V = (1-β) • Z + β • W)
    (fv : F (V-A) = 1) (xv : X (V-A) = 0) (xw : X (W-A) ≠ 0)
    (fn : F n = 0) (xn : X n = 0) (hn : H n = 1) :
    ∃ M : Space →ₗ[ℝ] ℝ, M n = 1 ∧ M (Z-A) = 0 ∧ M (W-A) = 0 ∧ M (V-A) = 0 := by
  let N := H - H (V-A) • F
  let M := N - (N (W-A) / X (W-A)) • X
  have nv : N (V-A) = 0 := by
    simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, fv, smul_eq_mul, mul_one, sub_self]
  have mv : M (V-A) = 0 := by
    simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, nv, xv, smul_zero, sub_zero]
  have mw : M (W-A) = 0 := by
    simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ xw, sub_self]
  have mn : M n = 1 := by
    simp only [M, N, LinearMap.sub_apply, LinearMap.smul_apply, hn, fn, xn, smul_zero, sub_zero]
  have rel : y • (V-A) = (1-β) • (Z-A) + β • (W-A) := by
    calc
      _ = (1-y) • A + y • V - A := by module
      _ = _ := by rw [cross]; module
  have mz : M (Z-A) = 0 := by
    have h := congrArg M rel
    rw [map_smul, mv, smul_zero, map_add, map_smul, map_smul, mw, smul_zero,
      add_zero, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_pos.mpr b1).ne'
  exact ⟨M,mn,mz,mw,mv⟩

end Tame.Arc

end
