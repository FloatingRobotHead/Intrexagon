module

public import Intrexagon.AngularMixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b z w s : ℝ} {I D V : Set ℝ} {C : Set Pt}

theorem signed_box_trace : View.SignedBoxTrace := by
  intro K t no fail I w
  by_contra h
  have z : Bent K t I := fun V sub win hv => h ⟨V,sub,win,hv⟩
  obtain ⟨J,D,C,p,s,b⟩ := both_scenes w z no fail
  exact fail ((em (Higher J K t p)).elim (s.only_higher b) (s.mixed b))

theorem box_trace : View.BoxTrace :=
  fun K t no => signed_box_trace K t (fun h => no h.inscribed)

end
end Tame.Angle

end
