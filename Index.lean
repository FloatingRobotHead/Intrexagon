module

public import Family
public import Tame.Stability

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Filter Topology
noncomputable section

def superbridgeIndex (K : Knot) : ENat :=
  ⨅ (J : Knot) (_ : AmbientIsotopic (range K.curve) (range J.curve)),
    ⨆ (H : Form) (_ : H ≠ 0), peakComponents J H

theorem superbridge_lower (A : IntrexagonTheorem) (K : Knot)
    (kn : ¬ IsUnknot (range K.curve)) : 3 ≤ superbridgeIndex K := by
  refine le_iInf fun J => le_iInf fun iso => ?_
  obtain ⟨_,_,⟨p,hp⟩,_,_,_,_,all⟩ := open_six A J (fun h => kn (iso.trans h))
  exact le_iSup_of_le p.1.toLinearMap (le_iSup_of_le (all p hp).2.1.1 (all p hp).2.2)
end
end Tame

end
