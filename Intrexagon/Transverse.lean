module

public import Intrexagon.Camera

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Placed
open Filter Topology Matrix Minor
noncomputable section

structure Placement (J : Camera) (K : Knot) (A B C D p : ℝ) : Prop where
  ab : A < B
  bc : B < C
  cd : C < D
  dp : D < p
  pa : p < A+1
  marks : ∃ θ ρ a b c d, Setup θ ρ a b c d ∧ AtPlane J K p A ρ a ∧ AtPlane J K p B θ b ∧
    AtPlane J K p C 1 c ∧ AtPlane J K p D 0 d

variable {J : Camera} {K : Knot} {A B C D p x : ℝ}

theorem Placement.first (p₀ : Placement J K A B C D p)
    (available : Available₁ (signal J K p) A B C D)
    (bx : B < x) (xc : x < C) (pos : 0 < signal J K p x) :
    Minor.HasCertificate K := by
  obtain ⟨θ,ρ,a,b,c,d,h,a₀,b₀,c₀,d₀⟩ := p₀.marks
  obtain ⟨α,β,γ,ν,⟨ma,mb,mc,md⟩,test⟩ := available.choose h
  exact Reach.inscribed p₀.ab bx xc p₀.cd p₀.dp p₀.pa
    (a₀.reach ma) (b₀.reach mb) (reach_off pos) (c₀.reach mc) (d₀.reach md)
    J.view (test.test h)

theorem Placement.second (p₀ : Placement J K A B C D p)
    (available : Available₂ (signal J K p) A B C D)
    (ax : A < x) (xb : x < B) (pos : 0 < signal J K p x) :
    Minor.HasCertificate K := by
  obtain ⟨θ,ρ,a,b,c,d,h,a₀,b₀,c₀,d₀⟩ := p₀.marks
  obtain ⟨α,β,γ,ν,⟨ma,mb,mc,md⟩,test⟩ := available.choose h
  exact Reach.inscribed ax xb p₀.bc p₀.cd p₀.dp p₀.pa
    (a₀.reach ma) (reach_off pos) (b₀.reach mb) (c₀.reach mc) (d₀.reach md)
    J.view (test.test h)

end
end Tame.Placed

end
