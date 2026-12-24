module

public import FrameAlternatives
public import RearMany
public import WindingTransfer
public import FullTuples

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def MissPossible (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (ν : ℝ)
    (Hit : (FrameBase τ → ℝ → Model.Point) → Set Space → Set (FrameBase τ)) : Prop :=
  ∀ D : Set (Set (FrameBase τ) × Set Space), D.Countable →
    (∀ a ∈ D, IsCompact a.1 ∧ IsTotallyDisconnected a.1 ∧
      (∀ x ∈ a.1, ¬ CollinearFrame K hw hs x) ∧ a.2 ∈ Support.planes K) →
    ∃ E : FrameBase τ → ℝ → Model.Point, Continuous E.uncurry ∧
      (∀ d u, E (topEdge d,u) = E (bottom d,u)) ∧
      (∀ x, ∀ r ∈ Icc 0 (lastStation K), ‖E x r‖ < ν) ∧
      (∀ P ∈ Support.planes K, IsClosed (Hit E P)) ∧ ∀ a ∈ D, ∀ x ∈ a.1, x ∉ Hit E a.2

end
end Tame.Ray.Box

end
