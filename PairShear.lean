module

public import PairSpace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PairArc
open Set Topology
noncomputable section

theorem center (f g : ℝ → ℂ) (cf : Continuous f) (cg : Continuous g) :
    Motion (curve f g) (curve (fun t => (f t - g t)/2) (fun t => -((f t - g t)/2))) := by
  let b (x : ℝ) := (f x + g x)/2
  have cb : Continuous b := by unfold b; fun_prop
  let F (t : Time) (z : E) : E := (z.1,z.2-t.val • b z.1)
  let G (t : Time) (z : E) : E := (z.1,z.2+t.val • b z.1)
  have cF : Continuous (fun z : Time × E => F z.1 z.2) := by unfold F; fun_prop
  have cG : Continuous (fun z : Time × E => G z.1 z.2) := by unfold G; fun_prop
  refine Motion.of_inverse F G cF cG (by intros; simp [G,F]) (by intros; simp [F,G])
    (by intro x; simp [F]) ?_
  apply image_curve <;> intro t <;> simp [F,b] <;> ring

end
end Tame.PairArc

end
