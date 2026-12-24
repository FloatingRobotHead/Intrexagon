module

public import WildIntrexagon
public import Intrexagon.StrictClaim
public import Intrexagon.ChartComplete

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set

theorem boxes_of_no_certificate (K : Knot) (no : ¬ Minor.HasCertificate K) :
    ∀ t, View.BoxAt K t :=
  let cuts := cuts_of_ends Level.finish_ends
  View.signed_boxes Angle.signed_box_trace cuts.signed_line cuts.signed_plane no

theorem unknot_of_no_certificate (K : Knot) (no : ¬ Minor.HasCertificate K) :
    IsUnknot (range K.curve) :=
  View.unknot_of_boxes K no (boxes_of_no_certificate K no)

theorem universal_certificate (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    Minor.HasCertificate K :=
  Classical.byContradiction fun no => nontrivial (unknot_of_no_certificate K no)

end Tame

end
