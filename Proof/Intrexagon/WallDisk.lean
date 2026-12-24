module

public import Intrexagon.WallArrangement
public import TerminalFlatPush
public import FlatTower
public import FlatLoose

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace WeakSakuma
open Set Function Topology Tower Position Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ} {R : ℝ}

theorem Wall.disk (w : Wall F) (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (total : TotalOne (OnePoint.some ∘ F)) :
    ∃ m, Nonempty (SlopeSquare F m) := by
  obtain ⟨m,em,f,h⟩ := winding_one_disk r3_dim cf hi ho total
  obtain ⟨R,b⟩ := ((compact_tube.image cf).union
    (isCompact_range h.cont)).isBounded.subset_ball 0
  have big : F '' Tube ⊆ Metric.ball (0:R3) R := subset_union_left.trans b
  have small := subset_union_right.trans b
  obtain ⟨P,ad⟩ := w.presentation cf hi ho big m
  have poly := w.polygon cf m
  have flat := P.flat_tower_of_lines cf poly.hulls.flat_cover h em (h.in_exterior hi small)
    (fun H => H.flat_top cf h em ad small (H.atlas cf hi ho big ad))
  obtain ⟨g,gf,edge⟩ := w.boundary m
  obtain ⟨d,c,i,l,bd,o⟩ := (flat.loose poly.hulls).prescribe em.isEmbedding em.injective gf edge
  exact ⟨m,⟨d,c,i,Tame.Poly.formulas_iff.mpr l,bd,o⟩⟩

end
end WeakSakuma

end
