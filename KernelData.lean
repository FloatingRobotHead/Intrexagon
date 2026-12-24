module

public import PairAvoid
public import Tame.LineAndPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable {τ w : ℝ}

abbrev FramePair := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

def pairClock (w : ℝ) (i : FramePair) (x : FrameBase τ) :=
  (clock w x i.val.1, clock w x i.val.2)

theorem pairClock_continuous (w : ℝ) (i : FramePair) :
    Continuous (pairClock (τ := τ) w i) :=
  (clock_continuous w _).prodMk (clock_continuous w _)

def FlatFrame (K : Knot) (w : ℝ) (x : FrameBase τ) : Prop :=
  ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧
    ∀ i, clock w x i ∈ interior (K.curve ⁻¹' {y | H y = d})

end
end Tame.Ray.Box

end
