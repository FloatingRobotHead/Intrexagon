module

public import Tame.StandardBraidView

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.OneHole.Extraction.SideDiagram
open Set
noncomputable section

noncomputable def triangleUpperHeight (p : ScreenPlane) := (3-min p.1 p.2)/4
noncomputable def pentagonUpperHeight (p : ScreenPlane) := min (max p.1 p.2) |p.2-p.1|

noncomputable def closedCentered (i : Fin 6) (s : ℝ) : ScreenPlane × ℝ :=
  let x := edge (standardVertices i) (standardVertices (i+1)) s
  (centered x,x 2)

end
end Tame.OneHole.Extraction.SideDiagram

end
