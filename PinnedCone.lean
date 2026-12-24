module

public import ConeSeries
public import ConeArc
public import ShapeLimit
public import ConeTags

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Split
noncomputable section

structure PinnedCone {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K)
    (P I J : Set Space) (b : ∀ n, (R n).B) : Prop where
  listed : P ∈ Support.planes K
  left : SectionInterval K P I
  right : SectionInterval K P J
  universal : ∀ n, ∀ A : PlaneEquation P, (R n).Universal (b n) P A
  ends : ∀ n, ∀ v ∈ connectedComponent (b n),
    v.val 0 ∈ I ∧ v.val 1 ∈ I ∧ v.val 2 ∈ J ∧ v.val 3 ∈ J

end
end Tame.Ray.Box

end
