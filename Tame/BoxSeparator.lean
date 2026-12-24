module

public import Tame.CubeMesh
public import Tame.BoxColor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι]

abbrev Dir (ι : Type) := Option (Option ι)

def pack (x : Dir ι → Time) : Sq ι :=
  (x none,x (some none),fun i => x (some (some i)))

omit [Fintype ι] in
lemma pack_cont : Continuous (pack (ι := ι)) :=
  (continuous_apply _).prodMk ((continuous_apply _).prodMk
    (continuous_pi (fun _ => continuous_apply _)))

end
end Tame.Ray.Box

end
