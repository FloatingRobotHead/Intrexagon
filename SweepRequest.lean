module

public import SweepCone
public import HitTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem LateRecord.sweep_side {A : ScaleArray K L} {E : PlaneEquation A.P} {rev : Bool}
    {u : ℝ} {m n k : ℕ} {i j : Fin 6} {z : (A.test m n k).S}
    (h : A.LateRecord E rev u i j z) :
    (A.test m n k).side E.H E.d z.val (sweepAxis rev) (-u) := by
  have zero := h.2.2.1
  cases rev
  · change i = 0 at zero
    simpa [zero,sweepAxis,Model.orient] using h.1.2.2.1
  · have mir : ∀ l, mirrorLabel l = 0 ↔ l = 5 := by decide
    have eq : j = 5 := (mir j).mp zero
    simpa [eq,sweepAxis,Model.orient] using h.1.2.2.2

end
end Tame.Ray.Box.ScaleArray

end
