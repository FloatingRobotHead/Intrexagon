module

public import Intrexagon.WallChart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace WeakSakuma
open Set Function Topology Tower Position Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ} {R : ℝ}

theorem Wall.presentation (w : Wall F) (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (big : F '' Tube ⊆ Metric.ball (0:R3) R) (m : ℤ) :
    ∃ P : Presentation F R, P.Adapted m := by
  have poly := (w.polygon cf m).hulls
  obtain ⟨J,fj,A,eq,sat⟩ := exterior_arrangement_from_boundary cf hi ho w.planes R poly
  exact ⟨A.presentation eq,⟨A.center,fun _ => rfl⟩,A.exterior_links eq cf hi ho big,
    ⟨{i | A.center i ∈ range (slope F m)},fun x => A.point_marked_iff sat x.property⟩,
    fun x p => A.cover_dim poly.flat_cover sat x.property p⟩

end
end WeakSakuma

end
