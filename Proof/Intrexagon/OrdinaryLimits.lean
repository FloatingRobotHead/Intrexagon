module

public import Intrexagon.ErrorEnvelope

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def ordinaryErrors (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) : Set Flow.Times :=
  {u | u.1 ∈ P ∧ u.2 ∈ Q ∧ Bond J K p u.2 u.1 ∧ ordinate J K p u.1 ≠ 0}

structure CutSetup (J : Camera) (K : Knot) (p L t R b d : ℝ)
    (m : Mode) (D I P Q : Set ℝ) (f : ℝ → Strip) : Prop where
  B : TerminalB J K p m D b d
  r : Target J K p L t R
  v : Survey J K p t m
  lb : L ≤ b
  dr : d ≤ R
  prev : ∀ j ∈ closure Q, j ∈ D ∧ j ∈ Icc L b
  earlier : ∀ j ∈ Q, j < b
  next : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R
  endP : ∀ i ∈ closure P, i ∈ P ∨ i = b
  inc : ∀ i ∈ P, Icc d i ⊆ D
  tk : Pieces (Chord.image J K p) I P Q
  lower : LowerBy (Chord.image J K p) f I

variable {a b c d p t i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D Q P I T : Set ℝ}
  {f : ℝ → Strip} {s : Bool}

theorem ordinary_sub : ordinaryErrors J K p P Q ⊆ P ×ˢ Q :=
  fun _ h => ⟨h.1,h.2.1⟩

theorem ordinary_closure (h : (i,j) ∈ closure (ordinaryErrors J K p P Q)) :
    i ∈ closure P ∧ j ∈ closure Q :=
  closure_minimal (ordinary_sub.trans (prod_mono subset_closure subset_closure))
    (isClosed_closure.prod isClosed_closure) h

theorem CutSetup.high (h : CutSetup J K p L t R b d m D I P Q f) (mi : i ∈ P) :
    front J K p i := h.r.live _ ⟨h.lb.trans (h.next _ mi).2.1.le,(h.next _ mi).2.2⟩

theorem CutSetup.low (h : CutSetup J K p L t R b d m D I P Q f) (mj : j ∈ closure Q) :
    front J K p j := h.r.live _ ⟨(h.prev _ mj).2.1,(h.prev _ mj).2.2.trans (h.B.lt.le.trans h.dr)⟩

theorem CutSetup.limit (h : CutSetup J K p L t R b d m D I P Q f)
    (z : (i,j) ∈ closure (ordinaryErrors J K p P Q)) (ji : j < i) :
    Bond J K p j i := by
  obtain ⟨mi,mj⟩ := ordinary_closure z
  have ir : i ≤ R := (h.endP _ mi).elim (fun u => (h.next _ u).2.2)
    (fun e => e.trans_le (h.B.lt.le.trans h.dr))
  exact h.r.bond_closed h.v.reg.v (h.prev _ mj).2.1 ji ir
    ((mem_closure_iff_frequently.mp z).mono fun _ e => e.2.2.1)

theorem CutSetup.no_interior (h : CutSetup J K p L t R b d .plane D I P Q f)
    (mi : i ∈ P) (mj : j ∈ Q) (zero : ordinate J K p i = 0) :
    (i,j) ∉ closure (ordinaryErrors J K p P Q) := by
  intro z
  have u := h.prev _ (subset_closure mj)
  have c := h.next _ mi
  have bond := h.limit z ((h.earlier _ mj).trans c.2.1)
  have miss := (h.B.deficient h.r h.v u.1 c.1 u.2.1 (h.earlier _ mj) c.2.1 c.2.2
    h.dr).sign bond (Or.inl zero)
  obtain ⟨v,e,pin⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
    (pin_level bond.high bond.low miss)).exists
  exact e.2.2.2 ((pin e.2.2.1).trans zero)

theorem LeftMissing.no_ordinary (h : LeftMissing J K p b 0 s T (closure Q))
    (op : ∀ j ∈ Q, j < b) (mi : i ∈ T) (mj : j ∈ closure Q)
    (f0 : Bond J K p j i) : (i,j) ∉ closure (ordinaryErrors J K p P Q) := by
  intro z
  obtain ⟨a,u⟩ := h i mi j mj f0
  have ht : ∀ᶠ y in 𝓝 i, 0 ≤ orients s (level J K p 0) y :=
    (not_frequently.mp a).mono fun _ e => not_lt.mp e
  have low : ∀ᶠ x in 𝓝 j, x ∈ Q → orients s (level J K p 0) x ≤ 0 := by
    rcases u with l|⟨rfl,l⟩
    · exact (not_frequently.mp l).mono fun _ n _ => not_lt.mp n
    exact (before_cut l).mono fun _ n m => n (op _ m)
  obtain ⟨v,e,⟨y,g⟩,o⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
    ((ht.prod_nhds low).and (oriented_bound f0.high f0.low 0 s))).exists
  exact e.2.2.2 ((o y (g e.2.1)).2 e.2.2.1.on.symm)

end
end Tame.Level

end
