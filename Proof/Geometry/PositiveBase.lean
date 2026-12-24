module

public import MixedBracket
public import SweepConeDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot}

theorem side_iff_access (D : ConeTest K) {P : Set Space} (F : PlaneEquation P)
    (z : D.S) (i : Fin 6) (s : ℝ) :
    D.side F.H F.d z.val i s ↔ Access K F s (K.curve (D.time z.val i)) := by
  rw [access_curve]
  exact mem_closure_iff_frequently

end
end Tame.Ray.Box.Mixed

end
