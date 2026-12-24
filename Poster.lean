module

public import Intrexagon.Universal
public import Projection
public import Calvo
public import Harmonic
public import Index
public import HullPoint
public import Segment
public import Crooked
public import Lattice
public import Sticks
public import Visual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Poster

theorem intrexagon : Tame.IntrexagonTheorem := Tame.universal_intrexagon

abbrev fary_milnor := Tame.fary_milnor intrexagon
abbrev second_hull := Tame.second_hull intrexagon
abbrev milnor_six := Tame.milnor_six intrexagon
abbrev second_hull_segment := Tame.second_hull_segment intrexagon
abbrev crookedness := Tame.crookedness intrexagon
abbrev four_sections := Tame.four_sections intrexagon
abbrev open_six := Tame.open_six intrexagon
abbrev superbridge_lower := Tame.superbridge_lower intrexagon
abbrev solid_second_hull := Tame.Solid.solid_second_hull intrexagon
abbrev visual_angle := Tame.Solid.visual_angle intrexagon
abbrev six_sticks := Tame.six_sticks intrexagon
abbrev cubic_sticks := Tame.cubic_sticks intrexagon
abbrev fary_projection := Tame.fary_projection intrexagon
abbrev forced_collision := Tame.forced_collision intrexagon
abbrev rational_degree := Tame.rational_degree intrexagon
abbrev harmonic_degree := Tame.harmonic_degree intrexagon
abbrev four_avoiding := Tame.four_avoiding intrexagon
abbrev strict_ball := Tame.Solid.strict_ball intrexagon
abbrev six_pieces := Tame.six_pieces intrexagon
abbrev twelve_sticks := Tame.twelve_sticks intrexagon

end Poster

end
