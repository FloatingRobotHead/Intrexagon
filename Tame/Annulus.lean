module

public import Tame.RayEnd

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray
open Set
noncomputable section
variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ} {R : Base τ → ℝ → Space}

theorem marked_periodic (ef : ∀ d, f (topEdge d) = f (bottom d))
    (eR : ∀ d, R (topEdge d) = R (bottom d))
    {C : Set (Base τ × Time)} (d : Icc τ (1-τ))
    (eC : ∀ t, (topEdge d,t) ∈ C ↔ (bottom d,t) ∈ C) :
    bottom d ∈ marked K C R f ↔ topEdge d ∈ marked K C R f := by
  have eq (a : Time) : travel K (topEdge d,a) = travel K (bottom d,a) := by
    simpa [travel,topEdge,bottom,add_comm] using K.periodic a.val
  simp only [marked_iff K, ef, eR, eq, eC]

end
end Tame.Ray

end
