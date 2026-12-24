module

public import Tame.Stability

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.OneHole.Extraction.SideDiagram

abbrev ScreenPlane := ℝ × ℝ

noncomputable def standardVertices : Fin 6 → Space :=
  ![!₂[-5,-1,-1], !₂[0,4,4], !₂[4,0,-4], !₂[-1,-5,1],
    !₂[-1,7,1], !₂[7,-1,-1]]

noncomputable def centered (p : Space) : ScreenPlane := (p 0,p 1)

end Tame.OneHole.Extraction.SideDiagram

end
