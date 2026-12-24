module

public import AxisSigns
public import PicEqBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set
noncomputable section
variable {K : Knot} (D : ConeTest K) {P : Set Space}

def sweepHit (E : PlaneEquation P) (z : D.S) (rev : Bool) (x y r d : ℝ) : Prop :=
  D.cone E.H E.d z.val ((if rev then r else d)*x, (if rev then d else r)*y)

end
end Tame.Ray.Box.ConeTest

namespace Tame.Ray.Box.ScaleArray
open Set ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem sweep_request (A : ScaleArray K L) (m n k : ℕ) (E : PlaneEquation A.P)
    (rev : Bool) (f : Bool → ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ)
    (cf : ∀ i, Continuous (f i)) :
    ∃ z : (A.test m n k).S,
    ∃ hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)),
    ∃ (b : Bool) (x y : ℝ), A.mark z b < A.mark z (!b) ∧
      NearAxis ((A.test m n k).unsigned z.val) b x y ∧
      (A.test m n k).sweepHit E z rev x y
        (f (!rev) (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf (!rev) z))
        (f rev (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf rev z)) := by
  let D := A.test m n k
  have reg : D.Regular := (A.control.marked _).reg
  have hs : 0 < D.σ := A.control.pos.2.1.trans_eq (A.control.common (cell m n k)).2.1.symm
  have h : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  obtain ⟨N,good⟩ := (D.decay_uniform reg hs).exists
  obtain ⟨z,hz,hit⟩ :=
    h.2 (fun i q => f i q * decay N q.2.val)
      (fun i => (cf i).mul ((decay_cont N).comp continuous_snd.subtype_val))
  have ne : A.mark z false ≠ A.mark z true :=
    sub_ne_zero.mp (abs_pos.mp (A.control.pos.2.1.trans_le (A.sweep_gap z false)))
  obtain ⟨b,lt⟩ : ∃ b, A.mark z b < A.mark z (!b) :=
    ne.lt_or_gt.elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
  have sep := A.mark_sep z lt
  rw [← (A.control.common (cell m n k)).2.1] at sep
  refine ⟨z,hz,b,_,_,lt,good z (A.mark z false) (A.mark z true) b ?_,?_⟩
  · cases b <;> exact sep
  · cases rev <;> exact hit

theorem axis_request (A : ScaleArray K L) (m n k : ℕ) (E : PlaneEquation A.P) :
    ∃ (b : Bool) (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if b ∧ j ≠ 5 then -1 else 1) (if ¬b ∧ i ≠ 0 then -1 else 1) i j z ∧
      A.mark z b < A.mark z (!b) := by
  obtain ⟨z,hz,b,x,y,lt,ax,hit⟩ :=
    A.sweep_request m n k E false (fun _ _ => 1) (fun _ => continuous_const)
  simp only [sweepHit,Bool.false_eq_true,↓reduceIte,one_mul] at hit
  obtain ⟨i,j,ij,si,sj⟩ := (A.test m n k).axis_signs (A.pin.universal _ E) z hz
    (A.control.marked _).reg ax hit
  exact ⟨b,i,j,z,⟨hz,ij,si,sj⟩,lt⟩

end
end Tame.Ray.Box.ScaleArray

end
