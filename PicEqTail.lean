module

public import FiveSample

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem signed_tail (A : ScaleArray K L) (m n : ℕ) (E : PlaneEquation A.P)
    (i j : Fin 6) (a b : ℝ) (P : ∀ k, (A.test m n k).S → Prop)
    (pass : ∀ c : A.Cluster m n E a b, c.i = i → c.j = j →
      ∀ᶠ k in atTop, P (c.φ k) (c.z (c.φ k))) :
    ∀ᶠ k in atTop, ∀ z : (A.test m n k).S, A.Signed E a b i j z → P k z := by
  classical
  by_contra fail
  have many : ∃ᶠ k in atTop, ∃ z : (A.test m n k).S, A.Signed E a b i j z ∧ ¬ P k z := by
    apply (not_eventually.mp fail).mono
    intro k h
    push Not at h
    exact h
  obtain ⟨c,ei,ej,bad⟩ := A.subcluster m n E i j a b (fun k z => ¬ P k z) many
  obtain ⟨k,hk⟩ := (pass c ei ej).exists
  exact bad k hk

end
end Tame.Ray.Box.ScaleArray

end
