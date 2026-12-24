module

public import Intrexagon.RationalSupport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support
noncomputable section

structure CleanPlane (J : Camera) (K : Knot) (p : ℝ) : Prop where
  sparse : SparsePlane J K p
  three : ThreeHeights J K p
  corners : SeparateCorners J K p
  avoid : ∀ a b : ℚ, (b:ℝ) ≠ 0 → Avoids (look J a b) K p (ordinary J K p)

variable {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {J : Camera} {K : Knot}

theorem clean_plane [SecondCountableTopology Y] (f : Faithful J) (c : Continuous ξ)
    (l : EscapesLines (K.curve ∘ ξ))
    (flat : ∀ q r, J.Y (K.curve (ξ q) - K.curve (ξ r)) = 0) :
    ∀ᶠ r in residual Y, CleanPlane J K (ξ r) := by
  filter_upwards [typical J c l,three_heights c f l flat,separate_corners c (constrained_flat f l flat)] with r h three corners
  refine ⟨h.planar f c l (fun q => flat q r),three,corners,?_⟩
  intro a b n
  apply h.plane.avoids l (faithful_look f a n)
  · intro q
    simp [look,flat]
  intro i m
  rw [proj_look]
  exact mul_ne_zero (inv_ne_zero n) m

end
end Tame.Graph

end
