module

public import ClosedTests
public import SparsePlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

def timesOf (hw : 0 < w) (hs : w < 1/2) (z : TestPoint τ) :=
  orderedTimes hw hs z.1 z.2.1 z.2.2.1

theorem timesOf_cont (hw : 0 < w) (hs : w < 1/2) :
    Continuous (timesOf (τ := τ) hw hs) := by
  let forget : TestPoint τ → FullBase τ := fun z => (z.1,z.2.1,z.2.2.1)
  have cont : Continuous forget :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)
  exact continuous_pi fun i => (time_continuous hw hs i).comp cont

theorem carries_of_six {z : TestPoint τ} {P : Set Space}
    (on : ∀ i, K.curve (timesOf hw hs z i) ∈ P) : Carries K w z.1 P := by
  intro j
  rw [← six_frame K hw hs z.1 z.2.1 z.2.2.1 j]
  exact on (frameIndex j)

end
end Tame.Ray.Box

end
