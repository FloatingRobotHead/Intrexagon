module

public import Tame.StandardTorusTrace
public import Tame.StandardTorusSheetMatch
public import Tame.StandardTorusCrossingOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.OneHole.Extraction.SideDiagram
open Set Diagram.StandardMatch

theorem aligned_standard_is_mirror_trefoil
    (knot : ∃ K : Knot, range K.curve = (fun w : Space => Diagram.liftPoint (alignCentered (centered w)) (w 2)) ''
      range (polygonMap standardVertices)) :
    AmbientIsotopic ((fun w : Space => Diagram.liftPoint (alignCentered (centered w)) (w 2)) ''
      range (polygonMap standardVertices)) (torusTrefoil true) := by
  obtain ⟨F,motion,tri,pent⟩ := matched_torus_sheets
  exact standard_isotopic_of_marks F knot motion tri pent matched_height_isotopy

end Tame.OneHole.Extraction.SideDiagram

end
