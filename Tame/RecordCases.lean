module

public import Tame.Slide
public import Tame.FrameMap
public import Tame.SupportPlanes
public import Tame.SupportRecord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift
open Set Model
noncomputable section

def OnLine (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∀ r, K.curve (t r) - K.curve (t 0) ∈ Submodule.span ℝ {K.curve (t 1) - K.curve (t 0)}

variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

theorem Record.onLine_of_not_rank (low : ¬ R.RankTwo) : OnLine K R.t := by
  intro r
  have diff : cyclicIndex 0 ≠ cyclicIndex 1 := cyclicIndex_bijective.injective.ne (by decide)
  have mem := R.axis_of_not_transverse (k := cyclicIndex r) diff (fun h => low ⟨_,_,_,h⟩)
  simpa only [Record.Axis,R.at_time] using mem

theorem Record.support_if_few (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (few : R.AtMostTwoSided) :
    ∃ P ∈ Support.planes K, ∀ i, K.curve (R.t i) ∈ P := by
  refine ⟨{x | R.H x = R.a}, R.support_plane hb.ne' hd.ne' sec rank few, ?_⟩
  intro i
  rw [← R.at_time]
  exact R.plane _

end
end Tame.Lift

end
