module

public import Intrexagon.UniversalCertificate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Tame
open Set

theorem universal_intrexagon (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K :=
  (universal_certificate K nontrivial).inscribed

end Tame

end
