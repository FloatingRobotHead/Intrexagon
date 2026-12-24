module
public import StarSkeleton

@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Module
noncomputable section

theorem dual_support {I : Type} [Fintype I] [DecidableEq I] (φ : Dual Bit (Bits I)) :
    ∃ B : Finset I, φ = ∑ t ∈ B, readBit t := by
  let B := Finset.univ.filter (fun t => φ (atom t) ≠ 0)
  refine ⟨B,?_⟩
  apply (Pi.basisFun Bit I).ext
  intro t
  rw [LinearMap.sum_apply]
  change φ (atom t) = ∑ j ∈ B, atom t j
  have ev : (∑ j ∈ B, atom t j) = if t ∈ B then 1 else 0 := by
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  rw [ev]
  have one : ∀ z : Bit, z ≠ 0 → z = 1 := by decide
  by_cases h : φ (atom t) = 0
  · simp [B,h]
  simp [B,one _ h]

variable (S : Skeleton)

theorem fill_parity (distinct : S.Distinct) {A : Finset (Fin S.e)} {B : Finset (Fin S.f)}
    (fill : ∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) (i : Fin S.e) :
    Odd (B.filter (fun t => i ∈ S.sidesOf t)).card ↔ i ∈ A := by
  have h := fill (atom i)
  have eval : (∑ j ∈ A, atom i j) = if i ∈ A then 1 else 0 := by
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  simp only [eval,side_bit distinct,Finset.sum_boole] at h
  rw [Nat.odd_iff,← ZMod.val_natCast,h]
  split <;> simp_all only [ZMod.val_one,ZMod.val_zero,zero_ne_one]

end
end WeakSakuma.Terminal.Skeleton
end
