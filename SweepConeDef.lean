module

public import ForcedSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set
noncomputable section

def sweepAxis (b : Bool) : Fin 6 := if b then 5 else 0

variable {K : Knot} (D : ConeTest K) {P : Set Space}

def sweepNonneg (E : PlaneEquation P) (z : D.S) (b : Bool) : Prop :=
  ∀ j : Fin 6, j ≠ sweepAxis (!b) → ¬ D.side E.H E.d z.val j (-Model.orient j)

end
end Tame.Ray.Box.ConeTest

end
