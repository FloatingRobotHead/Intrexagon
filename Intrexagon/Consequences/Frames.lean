module

public import Intrexagon.Consequences.Tame.TriangleTest
public import Intrexagon.Consequences.ArcRealize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace IndependentIntrexagon.Hull
abbrev Six := Fin 6 → Space
def Order6 (f : Fin 6 → Fin 6) : Prop :=
  (∀ i, f i = i + f 0) ∨ (∀ i, f i = -i + f 0)
end IndependentIntrexagon.Hull

end
