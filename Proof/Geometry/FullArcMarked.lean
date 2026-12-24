module

public import FullArcOrder
public import CommonFar
public import ReflectSparse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool} {m n k : ℕ} {z : (A.test m n k).S}

def projected (rev : Bool) (t : Fin 6 → ℝ) :=
  if rev then fiveTimes (t ∘ fiveProjection 4 5) false else fiveTimes (t ∘ fiveProjection 0 1) true

def outsideTime (rev : Bool) (p : Fin 5 → ℝ) := if rev then p 4 - 1 else p 4 + 1

def liftedTime (rev : Bool) (u : ℝ) (p : Fin 5 → ℝ) (j : Fin 5) :=
  (if j = 4 then outsideTime rev p else p j) + (u - p 0)

theorem Marked.lifted (h : Marked A E rev z) (same : A.I = A.J)
    (full : FullArc K A.P A.I E a b) {p : Fin 5 → ℝ}
    (ord : Triangle.InOrder (!rev) p)
    (left : p 0 = projected rev (A.clock6 z) 0) (right : p 4 = projected rev (A.clock6 z) 4)
    (on : K.curve (p 3) ∈ A.J)
    (safe : K.curve (projected rev (A.clock6 z) 3) ∉ K.activeImage A.P →
      K.curve (p 3) ∉ K.activeImage A.P) :
    let u := finalTime rev a b
    let w := initialTime rev a b
    let x := liftedTime rev u p
    Arc.Ends K E.H E.d w u (x 4) ∧ Arc.Across w (x 3) (x 2) (x 1) u (x 4) ∧
      K.curve u = K.curve (p 0) ∧ ∀ j, K.curve (x j) = K.curve (p j) := by
  intro u w x
  obtain ⟨ia,hu,inc,out,plane,neg⟩ := h.2.2
  have e := full.terminal A.pin.left hu inc
  have eu : K.curve u = K.curve (p 0) := by
    rw [left]
    cases rev <;> simp only [projected,Bool.false_eq_true,↓reduceIte,curve_fiveTimes] <;> exact e
  have ev : K.curve (outsideTime rev p) = K.curve (p 4) := by
    unfold outsideTime
    split
    · exact K.periodic.sub_eq _
    exact K.periodic _
  have per := period_of_curve_eq eu.symm
  have inactive := safe (by
    cases rev <;> simp only [projected,Bool.false_eq_true,↓reduceIte,curve_fiveTimes] <;> exact ia)
  rw [← same] at on
  have rear : K.curve (outsideTime rev p) ∉ A.I ∧ K.curve (outsideTime rev p) ∈ A.P ∧
      Access K E (-1) (K.curve (outsideTime rev p)) := by
    rw [ev,right]
    cases rev <;> simp only [projected,Bool.false_eq_true,↓reduceIte,curve_fiveTimes] <;>
      exact ⟨out,plane,neg⟩
  have ord' : if rev then outsideTime rev p < p 0 ∧ p 0 < p 1 ∧ p 1 < p 2 ∧
      p 2 < p 3 ∧ p 3 < outsideTime rev p + 1
      else p 3 < p 2 ∧ p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < outsideTime rev p ∧
        outsideTime rev p < p 3 + 1 := by
    cases rev
    · have anti : StrictAnti p := ord.1
      have r := anti (show (0 : Fin 5) < 1 by decide)
      have span := ord.2
      exact ⟨anti (by decide),anti (by decide),r,span,add_lt_add_left (anti (by decide : (3:Fin 5) < 4)) _⟩
    have mono : StrictMono p := ord.1
    have r := mono (show (0 : Fin 5) < 1 by decide)
    have span := ord.2
    exact ⟨sub_lt_iff_lt_add.mpr span,r,mono (by decide),mono (by decide),
      by change p 3 < p 4 - 1 + 1; rw [sub_add_cancel]; exact mono (by decide)⟩
  have lift := full.across A.pin.left on inactive per rear.1 rear.2.1 rear.2.2 ord'
  refine ⟨lift.1,lift.2,eu,fun j => ?_⟩
  unfold x liftedTime
  rw [per]
  split
  · subst j; exact ev
  rfl

end
end Tame.Ray.Box.Common

end
