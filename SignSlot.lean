module

public import Tame.Model

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box

def slot : Fin 6 → Fin 5 := ![1,0,3,2,0,4]

theorem slot_ne {i j : Fin 6} (ij : i < j) (na : ¬ (i = 1 ∧ j = 4)) :
    slot i ≠ slot j := by
  revert na ij j i
  decide

end Tame.Ray.Box

end
