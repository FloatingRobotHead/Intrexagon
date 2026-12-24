module

public import Intrexagon.Strict

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor

def TameClaim : Prop :=
  ∀ K : Knot, IsTame K → ¬ IsUnknot (Set.range K.curve) → HasCertificate K

end Tame.Minor

end
