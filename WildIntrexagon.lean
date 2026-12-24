module

public import RoundTriangle
public import Intrexagon.AngularFinish

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set

open Level in

theorem cuts_of_ends (h : Level.FinishEnds) : Level.CutCases :=
  TwoCutMoves.cuts (after_ends h).two (Tip.repair_of_planar Tip.separate)

end Tame

end
