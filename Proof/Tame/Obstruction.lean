module

public import Tame.OrderedFamily
public import Tame.ThinFrames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Ray Ray.Box Ray.Split Lift Set
noncomputable section

def recordLine (K : Knot) (t : Fin 6 → ℝ) :=
  axisLine (K.curve (t 0)) (K.curve (t 1) - K.curve (t 0))

theorem listed_closed {K : Knot} {L : Set Space} (h : L ∈ Support.planes K) : IsClosed L := by
  obtain ⟨H,a,t,n,rfl,_⟩ := h
  exact isClosed_eq H.continuous continuous_const

end
end Tame

end
