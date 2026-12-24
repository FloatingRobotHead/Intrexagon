module

public import Intrexagon.SpatialEject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I B : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {T U : Set Z}
  {u : Z} {s t δ : ℝ} {M : Strip ≃ₜ Strip}
variable {P Q : Set ℝ} {z : ℝ}

structure Solo (f : ℝ → Strip) (I P Q B : Set ℝ) (z : ℝ) (u : Z) (U T : Set Z) : Prop where
  side : Side U u
  sparse : Graph.Thin T
  core : ∀ x ∈ visits f I u,
    ∀ᶠ t in 𝓝[I] x, (f t).1 < z → t ∈ Q → (f t).2 ∈ closure U
  edge : ∀ s ∈ visits f I u, s ∈ B →
    ∀ᶠ t in 𝓝[I] s, t ∈ P ∧ (f t).1 < z ∧ (f t).2 ∉ U ∧
      ((f t).2 ∈ closure U → (f t).2 ∈ T)

end
end Tame.Clear

end
