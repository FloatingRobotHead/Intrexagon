module

public import OpenPairsResolved
public import IntervalSquares

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set

theorem PreservesRound.of_common_loop {H : Space ≃ₜ Space} {S : Set Space}
    (hS : IsUnknot S) (hHS : IsUnknot (H '' S)) : PreservesRound H :=
  (AmbientIsotopic.conjugate hS H).symm.trans hHS

end Tame

end
