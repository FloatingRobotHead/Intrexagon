module

public import FixedArmShift
public import HitTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

def point (K : Knot) (rev : Bool) (t : ℝ) := K.curve (orientTime rev t)

theorem point_cont (K : Knot) (rev : Bool) : Continuous (point K rev) := by
  apply K.continuous.comp
  cases rev
  · exact continuous_id
  exact continuous_neg

theorem point_ne (K : Knot) (rev : Bool) (h : s < t) (ht : t < s+1) :
    point K rev s ≠ point K rev t := by
  cases rev
  · exact knot_distinct K h ht
  exact (knot_distinct K (neg_lt_neg h) (by linarith)).symm

namespace FixedArm
variable (arm : FixedArm A E rev x y)
include arm

theorem injective : InjOn (point K rev) (Icc x y) := by
  intro s hs t ht eq
  rcases lt_trichotomy s t with h|h|h
  · exact (point_ne K rev h (by linarith [arm.short,ht.2,hs.1]) eq).elim
  · exact h
  exact (point_ne K rev h (by linarith [arm.short,hs.2,ht.1]) eq.symm).elim

end FixedArm
end
end Tame.Ray.Box.Mixed

end
