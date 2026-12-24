module

public import HitTargets
public import HitField
public import SweepConeDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

def Spliced (A : ScaleArray K L) : Prop :=
  ∀ {m n k : ℕ} (E : PlaneEquation A.P) (rev : Bool) (z w : (A.test m n k).S),
    (A.test m n k).base z = (A.test m n k).base w →
    ∃ q : (A.test m n k).S,
      (A.test m n k).base q = (A.test m n k).base z ∧
      A.mark q (!rev) = A.mark z (!rev) ∧
      A.hitPoint rev q = A.hitPoint rev w ∧
      (∀ (i : Fin 6), i ≠ sweepAxis rev → ∀ s : ℝ,
        (A.test m n k).side E.H E.d q.val i s ↔ (A.test m n k).side E.H E.d z.val i s)

end
end Tame.Ray.Box.ScaleArray

end
