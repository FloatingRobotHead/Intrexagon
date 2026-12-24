module

public import ArmContinuum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y : ℝ}

private theorem shift_between {s t u : ℝ} {z : ℤ}
    (h : u ∈ Ioo (orientTime rev s + z) (orientTime rev t + z)) :
    orientTime rev (u-z) ∈ uIoo s t :=
  orientTime_between ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem shift_height {P : Set Space} (E : PlaneEquation P)
    (K : Knot) (r : Bool) (u : ℝ) (z : ℤ) :
    height K E r u = E.H (K.curve (orientTime r (u-z))) - E.d := by
  rw [← curve_shift K r (u-z) z,sub_add_cancel]
  rfl

theorem FixedArm.cut (arm : FixedArm A E rev x y) {r u a : ℝ} {p : Fin 5 → ℝ}
    (c : LateMixed A E rev a p) (xr : x < r) (ru : r < u) (uy : u < y)
    (pos : 0 < height K E rev r) (neg : height K E rev u < 0) :
    (0 < a → K.curve (p 1) ∈ A.I ∪ point K rev '' Icc x r) ∧
    (a < 0 → K.curve (p 1) ∈ A.J ∪ point K rev '' Icc r y) := by
  obtain ⟨lt,gt,len⟩ := oriented_turn c.turn
  obtain ⟨z,sx,yt,front,rear⟩ := arm.enclose
    (s := orientTime rev (p 0)) (t := orientTime rev (p 2))
    (by rw [orientTime_twice]; exact c.first) (by rw [orientTime_twice]; exact c.last)
    (lt.trans gt) len
  let q := orientTime rev (p 1) + (z:ℝ)
  have eq : point K rev q = K.curve (p 1) := by rw [point,curve_shift,orientTime_twice]
  rw [← eq]
  constructor
  · intro ha
    have qr : q ≤ r := by
      by_contra! bad
      rw [shift_height E K rev r z] at pos
      exact pos.not_ge (sub_nonpos.mpr (c.before ha _
        (shift_between (z := z) ⟨sx.trans_lt xr,bad⟩)))
    rcases le_total q x with h|h
    · exact .inl (front q ⟨add_le_add_left lt.le _,h⟩)
    exact .inr ⟨q,⟨h,qr⟩,rfl⟩
  intro ha
  have uq : u ≤ q := by
    by_contra! bad
    rw [shift_height E K rev u z] at neg
    exact neg.not_ge (sub_nonneg.mpr (c.after ha _
      (shift_between (z := z) ⟨bad,uy.trans_le yt⟩)))
  rcases le_total y q with h|h
  · exact .inl (rear q ⟨h,add_le_add_left gt.le _⟩)
  exact .inr ⟨q,⟨ru.le.trans uq,h⟩,rfl⟩

end
end Tame.Ray.Box.Mixed

end
