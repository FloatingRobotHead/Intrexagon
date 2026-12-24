module
public import WeakSakuma
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

def roundCircle : Set R3 := {x | x.1^2 + x.2.1^2 = 1 ∧ x.2.2 = 0}

namespace Ambient

variable {J : R3 → R3} {r : ℝ}

def length (x : R3) := ‖Complex.mk x.1 x.2.1‖

theorem is_round {x : R3} : x ∈ roundCircle ↔ length x = 1 ∧ x.2.2 = 0 := by
  have hs : x.1^2 + x.2.1^2 = length x ^ 2 := by
    rw [length, ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [pow_two]
  have n : 0 ≤ length x := norm_nonneg _
  change x.1 ^ 2 + x.2.1 ^ 2 = 1 ∧ _ ↔ _
  rw [hs]
  exact and_congr_left (fun _ => by constructor <;> intro h <;> nlinarith)

def e₁ : R3 := (1,0,0)
def p₁ : R3 →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
def p₂ : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
def p₃ : R3 →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

theorem pivot₁ {u : R3} (hu : u ≠ 0) :
    ∃ f : R3 →ₗ[ℝ] ℝ, f e₁ = 1 ∧ f u ≠ 0 := by
  by_cases x : u.1 = 0
  · by_cases y : u.2.1 = 0
    · refine ⟨p₁ + p₃,by change (1:ℝ)+0=1; simp,?_⟩
      change u.1 + u.2.2 ≠ 0
      rw [x,zero_add]
      exact fun z => hu (Prod.ext x (Prod.ext y z))
    exact ⟨p₁ + p₂,by change (1:ℝ)+0=1; simp,by change u.1 + u.2.1 ≠ 0; rwa [x,zero_add]⟩
  exact ⟨p₁,rfl,x⟩

end Ambient

end
end WeakSakuma
end
