module

public import SweepConeSigns
public import LateRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology ConeTest
noncomputable section

variable {K : Knot} {L : Set (Set Space)}

def ScaleArray.SweepRecords (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (m n k : ℕ) : Prop :=
  ∀ (z : (A.test m n k).S), (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    ∀ {b : Bool} {x y r d : ℝ}, NearAxis ((A.test m n k).unsigned z.val) b x y →
    A.mark z b < A.mark z (!b) → (A.test m n k).sweepHit E z rev x y r d →
    0 < r →
    (0 < d → (if b = rev then r ≤ d else d ≤ r) →
      b = rev ∧ ∃ i j, A.LateRecord E rev 1 i j z) ∧
    (d < 0 → b = rev ∧ ∃ i j, A.LateRecord E rev (-1) i j z) ∧
    (d = 0 → b ≠ rev → (A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1))

variable {A : ScaleArray K L} {E : PlaneEquation A.P} {m : ℕ} {rev : Bool}

theorem MixedEnds.sweep_records (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K)
    (ready : A.Ready m) (n : ℕ) :
    ∀ᶠ k in atTop, A.SweepRecords E rev m n k := by
  filter_upwards [mix.axis_records no ready n,
    ready.opposite no mix.distinct n E rev (mix.final _)] with k axis op
  let D := A.test m n k
  have reg : D.Regular := (A.control.marked _).reg
  have h : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  intro z inside b x y r d ax lt hit hr
  have order {i j : Fin 6} (rec' : A.LateRecord E rev (-1) i j z) : b = rev := by
    have near := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le rec'.2.1
    cases b <;> cases rev <;> first | rfl | exact (lt_asymm lt near).elim
  refine ⟨?_,?_,?_⟩
  · intro hd ratio
    obtain ⟨i,j,ij,si,sj⟩ := D.sweep_pos h z inside reg ax hit hr hd ratio
    obtain ⟨eq,rec'⟩ := axis b i j z ⟨inside,ij,si,sj⟩ lt
    exact ⟨eq,i,j,rec'⟩
  · intro hd
    obtain ⟨i,j,ij,si,sj⟩ := D.sweep_neg h z inside reg ax hit hr hd
    have rec' := (op i j z ⟨inside,ij,si,sj⟩).2 mix
    exact ⟨order rec',i,j,rec'⟩
  intro hd other
  rcases D.sweep_horiz h z inside reg ax hit hr hd with ok | ⟨i,j,ij,si,sj⟩
  · exact ok
  exact (other (order ((op i j z ⟨inside,ij,si,sj⟩).2 mix))).elim

end
end Tame.Ray.Box

end
