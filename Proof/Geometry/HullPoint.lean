module

public import Ball

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Real Filter Topology
noncomputable section

theorem second_hull (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    (Hull.secondHull K).Nonempty :=
  (Solid.solid_second_hull A K kn).mono interior_subset

end
end Tame

end
