module

public import Core
public import Mathlib.Algebra.Field.Periodic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Tame
open Set Direct
abbrev IntrexagonTheorem : Prop :=
  ∀ K : Knot, ¬ IsUnknot (range K.curve) → HasTrefoilHexagon K

def Zigzag (v : Fin 6 → Space) (H : Form) (s : ℝ) : Prop :=
  s < H (v 0) ∧ H (v 1) < s ∧ s < H (v 2) ∧ H (v 3) < s ∧ s < H (v 4) ∧ H (v 5) < s

end Tame

end
