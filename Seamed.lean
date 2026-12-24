module

public import RowData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Split
noncomputable section

namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)}

def Seamed (A : ScaleArray K L) : Prop :=
  ∀ (m n k : ℕ) i d u,
    (A.test m n k).E i (topEdge d,u) = (A.test m n k).E i (bottom d,u)

end ScaleArray
end
end Tame.Ray.Box

end
