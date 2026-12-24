module

public import WideReach
public import SquarePin
public import AllGrid
public import TwoIntervals
public import AllCuts
public import Intrexagon.StrictClaim
public import FullSurround
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ}

def WithinIntervals (K : Knot) (w : ℝ) (x : FrameBase τ) (I J : Set Space) : Prop :=
  ∀ i, ∀ t ∈ Icc (start x i) (start x i + gap w x i), K.curve t ∈ (if i then J else I)

end
end Tame.Ray.Box

end
