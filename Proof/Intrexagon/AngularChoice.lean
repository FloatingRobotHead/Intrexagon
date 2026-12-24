module

public import Intrexagon.AngularRestriction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a i k x y v r s L : ℝ} {F : Set ℝ} {A : Pt} {C H U : Set Pt}

def invert (J : Camera) : Camera := ⟨-J.L,-J.X,-J.Y⟩

theorem inv_faithful (f : Faithful J) : Faithful (invert J) := by
  intro i l x y
  simp [invert] at l x y
  exact f i l x y

@[simp] theorem inv_proj (J : Camera) (K : Knot) (t i : ℝ) :
    proj (invert J) K t i = proj J K t i := by
  simp [proj,alt,invert]

@[simp] theorem inv_depth (J : Camera) (K : Knot) (t i : ℝ) :
    depth (invert J) K t i = -depth J K t i := by
  simp [depth,invert]

theorem Rich.invert (h : Rich J C) : Rich (invert J) C := by
  intro U o n
  obtain ⟨H,s,k,a⟩ := h U o n
  refine ⟨H,s,k,?_⟩
  intro F nf
  obtain ⟨v,l,m,e⟩ := a _ nf
  exact ⟨-v,by simp [Tame.Angle.invert,l],by simpa [Tame.Angle.invert] using m,
    by simpa using e⟩

theorem Recurs.dichotomy (r : Recurs J K t A) :
    Approach J K t A ∨ Approach (invert J) K t A := by
  unfold Approach
  apply frequently_or_distrib.mp
  apply r.mono
  intro i h
  rcases h.1.lt_or_gt with n|n
  · exact Or.inl ⟨n,h.2⟩
  exact Or.inr (by simp [n,h.2])

end
end Tame.Angle

end
