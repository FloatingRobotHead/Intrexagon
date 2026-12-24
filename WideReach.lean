module

public import TestContinuum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set
noncomputable section

def Captures (K : Knot) (τ lo hi w : ℝ) : Prop :=
  ∀ {v : ℝ} (hv : 0 < v) (hv' : v < 1/2) (x : FrameBase τ) (i : Bool) (c : ℝ),
    c ∈ Icc (3/4 : ℝ) (5/4) → growth K hv hv' x i * c ∈ Icc lo hi → gap v x i ∈ Icc w (1-w)

end
end Tame.Ray.Box

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

end
end Tame.Ray.Split

end
