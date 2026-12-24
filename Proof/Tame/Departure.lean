module

public import Tame.Four
public import Tame.ImageSpan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift.Record
open Model Filter Topology
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

def RankTwo : Prop := ∃ i j k, Transverse R.P R.n i j k

theorem spanExchange (hb : b ≠ 0) (hd : d ≠ 0) (sec : Sectors (changed p b d v w))
    (rank : R.RankTwo) : R.SpanExchange := by
  intro i j k l
  exact exchange_transverse hb hd sec R.f R.projection R.injective R.unit R.plane rank

end
end Tame.Lift.Record

end
