module

public import ReflectFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift Displacement
noncomputable section
variable {K : Knot} (D : ConeTest K)

structure AdjustedHits (n : Space) (r : Corrections) (F : Field) (e : ℝ)
    (z : TestPoint D.τ) : Prop where
  red : D.adjustedRay n r false z.1 (D.value false z) -
    e • F false (vertices K D.w z.1,D.value false z) = travel K (z.1.1,z.2.1)
  blue : D.adjustedRay n r true z.1 (D.value true z) -
    e • F true (vertices K D.w z.1,D.value true z) = travel K (z.1.1,z.2.2.1)

theorem adjusted_mix {P : Set Space} (A : PlaneEquation P)
    {x : TestPoint D.τ} (real : D.Real x) (strict : D.strict x) :
    ∀ᶠ z in 𝓝 x, ∀ (r : Corrections) (F : Field) (e : ℝ), 0 < e →
      D.AdjustedHits A.n r F e z →
      mix (D.cols z) (fun k => D.heights A r z k / e) = D.target A.H F z := by
  filter_upwards [D.adjustedRay_eq real strict] with z heq r F e pe h
  obtain ⟨red,blue⟩ := h
  rw [heq] at red blue
  simpa only [D.heights_eq A] using
    D.mix_hits A.H A.d F (D.adjustedSix A.n r z) z pe.ne' red blue

end
end Tame.Ray.Box.ConeTest

end
