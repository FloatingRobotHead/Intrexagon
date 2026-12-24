module

public import Mathlib.LinearAlgebra.Determinant
public import TubeGlue
public import AmbientTransfer
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Tame.Continuum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Tame.LineAndPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Ray.Box
noncomputable section

def HomeomorphicCircle (S : Set Space) : Prop :=
  ∃ H : Space ≃ₜ Space, H '' S = roundCircle

theorem IsUnknot.homeomorphic {S : Set Space} (h : IsUnknot S) : HomeomorphicCircle S := by
  obtain ⟨G,_,_,_,e⟩ := h
  exact ⟨_,e⟩

end
end Tame

end
