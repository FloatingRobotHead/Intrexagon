module

public import Intrexagon.ChordModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Gap
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (a c U V H D M Y R W t : ℝ) : Rows :=
  ![mark a U (-M),mark c V Y,mark (t*W) H 0,mark (t*R) (-D) 0,eye,mark 0 0 Y]

theorem expansion (a c U V H D M k R W t : ℝ) :
    minors (model a c U V H D M (k*t) R W t) =
    (k*t*(-c), t*(k*a-M*R-k*R*t),
      M*(-c+t*R)+k*t*(-a+t*R), k*t^2*(W-R),
      k*t*((-c)*(D+H)+t*(W-R)*V), k*t*(-c),k*t^2*(W-R),
      t*((M+k*t)*(D*W+H*R)-k*(a*(D+H)-t*(W-R)*U)),
      (M+k*t)*((-c)*H+t*W*V) - k*t*(a*V-c*U)) := by
  simp [minors,base,model,four,eye_areas,four_marks]
  repeat' apply And.intro
  all_goals ring

end
end Tame.Gap

end
