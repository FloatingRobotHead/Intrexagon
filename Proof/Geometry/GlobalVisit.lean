module

public import GridVisit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot}

def InSection (K : Knot) (P : Set Space) : Set FourPoints :=
  {v | ∀ j, v j ∈ range K.curve ∩ P}

theorem section_compact {P : Set Space} (hp : P ∈ Support.planes K) :
    IsCompact (InSection K P) :=
  isCompact_pi_infinite (fun _ => (knot_compact K).inter_right (listed_closed hp))

end
end Tame.Ray.Box

end
