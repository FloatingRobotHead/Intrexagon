module

public import ClosedTests
public import PathRays

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split
open Set Box
noncomputable section

abbrev StageFrame := Time × (Fin 4 → Space)
def projectTest (K : Knot) {τ : ℝ} (w : ℝ) (y : Time × TestPoint τ) : StageFrame :=
  (y.1,vertices K w y.2.1)

end
end Tame.Ray.Split

end
