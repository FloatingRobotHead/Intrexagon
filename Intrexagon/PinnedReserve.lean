module

public import Intrexagon.Reserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I B : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {T U : Set Z}
  {u : Z} {M : Strip ≃ₜ Strip}
variable {b : ℝ} {Q : Set ℝ}

structure PinReserve (f : ℝ → Strip) (I Q B : Set ℝ) (b : ℝ) (u : Z) (U T : Set Z) : Prop where
  side : Side U u
  sparse : Graph.Thin T
  miss : b ∉ B
  core : ∀ᶠ t in 𝓝[I] b, t ∈ Q → (f t).2 ∈ closure U
  pin : ∀ i ∈ visits f I u, (f i).1 < (f b).1 → ∃ᶠ s in 𝓝[I] i, (f s).2 ∈ U
  edge : ∀ s ∈ visits f I u, s ∈ B →
    ∀ᶠ t in 𝓝[I] s, (f t).2 ∉ U ∧ ((f t).2 ∈ closure U → (f t).2 ∈ T)

def CanPin (f : ℝ → Strip) (I Q B : Set ℝ) (b : ℝ) (u : Z) :=
  IsClosed B ∧ ∃ U T, PinReserve f I Q B b u U T

end
end Tame.Clear

end
