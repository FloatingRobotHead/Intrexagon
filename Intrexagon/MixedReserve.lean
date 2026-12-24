module

public import Intrexagon.PinnedReserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I B : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {T U : Set Z}
  {u : Z} {M : Strip ≃ₜ Strip}
variable {b z : ℝ} {P Q : Set ℝ}

def Backed (f : ℝ → Strip) (I Q : Set ℝ) (z : ℝ) (u : Z) (U : Set Z) (x : ℝ) :=
  (∀ᶠ t in 𝓝[I] x, (f t).1 < z → t ∈ Q → (f t).2 ∈ closure U) ∨
  (∀ᶠ t in 𝓝[I] x, (f t).2 = u → ∃ᶠ j in 𝓝[I] t, (f j).2 ∈ U)

structure Mixed (f : ℝ → Strip) (I P Q B : Set ℝ) (z : ℝ) (u : Z) (U T : Set Z) : Prop where
  side : Side U u
  sparse : Graph.Thin T
  core : ∀ x ∈ visits f I u, Backed f I Q z u U x
  edge : ∀ s ∈ visits f I u, s ∈ B →
    ∀ᶠ t in 𝓝[I] s, t ∈ P ∧ (f t).1 < z ∧ (f t).2 ∉ U ∧
      ((f t).2 ∈ closure U → (f t).2 ∈ T)

def CanMix (f : ℝ → Strip) (I P Q B : Set ℝ) (b : ℝ) (u : Z) :=
  IsClosed B ∧ ∃ z U T, z < (f b).1 ∧ Mixed f I P Q B z u U T

end
end Tame.Clear

end
