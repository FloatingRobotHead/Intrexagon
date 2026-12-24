module

public import FullArcLimit
public import SweepSeamCurve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {q : Fin 6 → ℝ} {rev : Bool} {u : ℝ}

theorem segment_lift (le : q 3 ≤ q 4)
    (front : K.curve u = K.curve (projected rev q 0)) :
    let y := liftedTime rev u (projected rev q)
    ∀ t ∈ uIcc (y 3) (y 2), ∃ s ∈ Icc (q 3) (q 4), K.curve t = K.curve s := by
  intro y t ht
  let d := u - projected rev q 0
  refine ⟨t - d,?_,((period_of_curve_eq front.symm).sub_eq t).symm⟩
  change t ∈ uIcc (projected rev q 3 + d) (projected rev q 2 + d) at ht
  rw [← preimage_sub_const_uIcc,mem_preimage] at ht
  cases rev
  · change t-d ∈ uIcc (q 3+0) (q 4+0) at ht
    rwa [add_zero,add_zero,uIcc_of_le le] at ht
  change t-d ∈ uIcc (q 4+0) (q 3+0) at ht
  rwa [add_zero,add_zero,uIcc_of_ge le] at ht

end
end Tame.Ray.Box.Common

end
