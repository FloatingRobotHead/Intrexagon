module

public import Intrexagon.AngularDust
public import Intrexagon.EnterBody

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p a b d i j k x y z u w s L R : ℝ} {D F V W : Set ℝ}
  {A B : Pt} {H : Set Pt}
open Graph Level
variable {q : D} {φ : Pt →L[ℝ] ℝ} {w₀ : ThreeTimes}

theorem coincide (f : Faithful J) (b : OnBeam K i w₀) (a : FrameHit J K p H w₀)
    (d : proj J K p w₀.1 = proj J K p w₀.2.2) :
    proj J K p w₀.2.1 = proj J K p w₀.1 ∧
      (K.curve i ≠ K.curve p → J.L (ray K p i) ≠ 0 ∧ proj J K p i = proj J K p w₀.1) := by
  have m := b.between a.first a.last a.mid
  rw [← d] at m
  constructor
  · obtain ⟨x,y,_,_,z,w⟩ := m
    rw [← add_smul,z,one_smul] at w
    exact w.symm
  intro n
  obtain ⟨x,y,e⟩ := b.spine p
  rw [same_beam f a.first a.last d,smul_smul,← add_smul] at e
  have k : x+y*(alt J K p w₀.1 / alt J K p w₀.2.2) ≠ 0 := by
    intro z
    rw [z,zero_smul] at e
    exact n (sub_eq_zero.mp e)
  refine ⟨by rw [e,map_smul,smul_eq_mul]; exact mul_ne_zero k (ne_of_gt a.first),?_⟩
  change coords J (ray K p i) = coords J (ray K p w₀.1)
  rw [e,coords_scale J k]

end
end Tame.Angle

end
