module

public import Intrexagon.EdgeLoops

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S U D K : Set R3} {x y : R3} {E F : R3 ≃ₜ R3} {f : R3 → ℝ} {a b d e : Plane → R3}

structure Raise (U : Set R3) (f : R3 → ℝ) (E : R3 ≃ₜ R3) : Prop where
  pl : PL.Both E
  off : EqOn E id Uᶜ
  grows : ∀ y, f y ≤ f (E y)
  zero : ∀ y, f y = 0 → f (E y) = 0 → E y = y

theorem Raise.trans (a : Raise U f E) (b : Raise U f F) : Raise U f (E.trans F) := by
  refine ⟨a.pl.trans b.pl,fun x h => (congrArg F (a.off h)).trans (b.off h),
    fun x => (a.grows x).trans (b.grows _),?_⟩
  intro x h e
  have m := a.grows x
  have n := b.grows (E x)
  rw [Homeomorph.trans_apply] at e ⊢
  have k : f (E x) = 0 := le_antisymm (n.trans_eq e) (h.symm.trans_le m)
  rw [b.zero _ k e,a.zero _ h k]

structure Weight (S D : Set R3) (f : R3 → ℝ) : Prop where
  cont : ContinuousOn f S
  pl : Form S f
  nn : ∀ x ∈ S, 0 ≤ f x
  zero : ∀ x ∈ S, f x = 0 ↔ x ∈ D

end
end Tame.Cut

end
