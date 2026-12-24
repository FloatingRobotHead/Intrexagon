module

public import Lateral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology

def ArmEnd (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (J : Set Space) (rev : Bool) : Prop :=
  ∀ x q y : ℝ, (if rev then y < q ∧ q < x ∧ x < y+1 else x < q ∧ q < y ∧ y < x+1) →
    K.curve x ∉ J → K.curve y ∈ J →
    (∃ m ∈ uIoo x y, d < H (K.curve m)) ∧
    ((∃ᶠ m in 𝓝 q, H (K.curve m) < d) →
      (∃ m ∈ uIoo q y, d < H (K.curve m)) ∨
      ((∃ᶠ m in 𝓝 q, d < H (K.curve m)) ∧
        (∃ᶠ m in 𝓝 q, q ∈ uIoo y m ∧ H (K.curve m) < d)))

theorem SectionInterval.outside {K : Knot} {P I J : Set Space}
    (hi : SectionInterval K P I) (hj : SectionInterval K P J) (ne : I ≠ J)
    {X : Space} (hx : X ∈ I) : X ∉ J := by
  exact fun hy => ne ((hi.join hx).trans (hj.join hy).symm)

end Tame.Ray.Box

end
