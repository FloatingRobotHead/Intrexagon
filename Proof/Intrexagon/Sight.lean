module

public import OrderedHex

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Sight
open Filter Set Topology
noncomputable section

def Six (K : Knot) (a b x c d p : ℝ) : Prop :=
  a < b ∧ b < x ∧ x < c ∧ c < d ∧ d < p ∧ p < a+1 ∧
    Minor.Certified ![K.curve a,K.curve b,K.curve x,K.curve c,K.curve d,K.curve p]

variable {K : Knot} {a b x c d p : ℝ}

theorem Six.inscribed (h : Six K a b x c d p) : Minor.HasCertificate K := by
  obtain ⟨ab,bx,xc,cd,dp,pa,hex⟩ := h
  exact Directions.ordered_hex (.inl ⟨ab,bx,xc,cd,dp,pa⟩) hex

end
end Tame.Sight

end
