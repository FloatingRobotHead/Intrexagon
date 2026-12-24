module

public import Tame.Obstruction
public import Tame.LineList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Ray Ray.Box Ray.Split Lift Set
noncomputable section

def rearLine (K : Knot) (t : Fin 6 → ℝ) :=
  axisLine (K.curve (t 3)) (K.curve (t 4) - K.curve (t 3))

theorem ordered_rearLine (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (x : FrameBase τ) (a b : Time) :
    through K (wz K hw hs x) = rearLine K (orderedTimes hw hs x a b) :=
  wz_line K hw hs x

theorem common_line {K : Knot} {t : Fin 6 → ℝ} (ord : StrictMono t)
    (width : t 5 < t 0 + 1) (line : OnLine K t) :
    rearLine K t = recordLine K t := by
  have ne := knot_distinct K (ord (show (3:Fin 6) < 4 by decide))
    (by linarith [ord (show (0:Fin 6) < 3 by decide), ord (show (4:Fin 6) < 5 by decide)])
  exact chord_line (A := K.curve (t 0)) (V := K.curve (t 1) - K.curve (t 0))
    (line 3) (line 4) ne

end
end Tame

end
