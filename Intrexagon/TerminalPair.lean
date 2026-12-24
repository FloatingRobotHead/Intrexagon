module

public import Intrexagon.ExpansionLimits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

structure TerminalB (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ)
    (b d : ℝ) : Prop extends BPair J K p m b d where
  stop : ∀ a ∈ D, ∀ c ∈ D, FPair J K p m a c → ¬ Outward J K p m b d a c

structure TerminalF (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ)
    (a c : ℝ) : Prop where
  pair : FPair J K p m a c
  stop : ∀ b ∈ D, ∀ d ∈ D, BPair J K p m b d →
    ¬ Outward J K.back (-p) m (backwards c) (backwards a) (backwards d) (backwards b)

def Encompass (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (x y i j : ℝ) :=
  Earlier J K p m i x ∧ Earlier J K p m y j

def FinishPair (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ) (x y : ℝ) :=
  ∃ i ∈ D, ∃ j ∈ D, Encompass J K p m x y i j ∧
    (TerminalB J K p m D i j ∨ TerminalF J K p m D i j)

def Stage (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ) (x y : ℝ)
    (P : ℝ → ℝ → Prop) :=
  {w : ℝ × ℝ // w.1 ∈ D ∧ w.2 ∈ D ∧ Encompass J K p m x y w.1 w.2 ∧ P w.1 w.2}

variable {J : Camera} {K : Knot} {p L t R x y i j : ℝ} {m : Mode} {D : Set ℝ}

theorem TerminalF.back (h : TerminalF J K p m D i j) :
    TerminalB J K.back (-p) m (backwards '' D) (backwards j) (backwards i) := by
  refine ⟨h.pair,?_⟩
  rintro _ ⟨d,md,rfl⟩ _ ⟨b,mb,rfl⟩ u
  exact h.stop _ mb _ md (by simpa only [FPair,back_twice,neg_neg,back_back] using u)

theorem TerminalB.back (h : TerminalB J K p m D i j) :
    TerminalF J K.back (-p) m (backwards '' D) (backwards j) (backwards i) := by
  refine ⟨h.toBPair.reverse,?_⟩
  rintro _ ⟨c,mc,rfl⟩ _ ⟨a,ma,rfl⟩ u
  simpa only [back_twice,neg_neg,back_back] using h.stop _ ma _ mc u

theorem Encompass.copy (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (x y : ℝ) :
    Encompass J K p m x y x y := ⟨Or.inl le_rfl,Or.inl le_rfl⟩

theorem Encompass.next {a c : ℝ} (e : Encompass J K p m x y i j)
    (w : Outward J K p m i j a c) : Encompass J K p m x y a c :=
  ⟨Earlier.trans (Or.inl w.first) e.1,e.2.trans w.more⟩

theorem Encompass.more {a c : ℝ} (e : Encompass J K p m x y i j)
    (w : Outward J K.back (-p) m (backwards j) (backwards i) (backwards c) (backwards a)) :
    Encompass J K p m x y a c := ⟨w.other.1.trans e.1,e.2.trans (Or.inl w.other.2)⟩

theorem nextB (bad : ¬ FinishPair J K p m D x y)
    (w : Stage J K p m D x y (BPair J K p m)) :
    ∃ u : Stage J K p m D x y (FPair J K p m), Outward J K p m w.val.1 w.val.2 u.val.1 u.val.2 := by
  obtain ⟨i,j,e,b⟩ := w.property
  by_contra no
  apply bad
  refine ⟨_,i,_,j,e,Or.inl ⟨b,?_⟩⟩
  intro a ma c mc f o
  exact no ⟨⟨(a,c),ma,mc,e.next o,f⟩,o⟩

theorem nextF (bad : ¬ FinishPair J K p m D x y)
    (u : Stage J K p m D x y (FPair J K p m)) :
    ∃ w : Stage J K p m D x y (BPair J K p m), Outward J K.back (-p) m
      (backwards u.val.2) (backwards u.val.1) (backwards w.val.2) (backwards w.val.1) := by
  obtain ⟨i,j,e,f⟩ := u.property
  by_contra no
  apply bad
  refine ⟨_,i,_,j,e,Or.inr ⟨f,?_⟩⟩
  intro b mb d md g o
  exact no ⟨⟨(b,d),mb,md,e.more o,g⟩,o⟩

theorem terminate (stop : Run J K p m L R → False) (sub : D ⊆ Icc L R)
    (mx : x ∈ D) (my : y ∈ D) (pair : BPair J K p m x y ∨ FPair J K p m x y) :
    FinishPair J K p m D x y := by
  by_contra bad
  choose f fw using nextB bad
  choose g gw using nextF bad
  have start : Nonempty (Stage J K p m D x y (BPair J K p m)) := by
    rcases pair with h|h
    · exact ⟨⟨(x,y),mx,my,Encompass.copy _ _ _ _ _ _,h⟩⟩
    exact ⟨g ⟨(x,y),mx,my,Encompass.copy _ _ _ _ _ _,h⟩⟩
  let w : ℕ → Stage J K p m D x y (BPair J K p m) :=
    Nat.rec (Classical.choice start) (fun _ u => g (f u))
  let run : Run J K p m L R := {
    b := fun n => (w n).val.1
    d := fun n => (w n).val.2
    a := fun n => (f (w n)).val.1
    c := fun n => (f (w n)).val.2
    B := fun n => (w n).property.2.2.2
    F := fun n => (f (w n)).property.2.2.2
    lb := fun n => (sub (w n).property.1).1
    dr := fun n => (sub (w n).property.2.1).2
    la := fun n => (sub (f (w n)).property.1).1
    cr := fun n => (sub (f (w n)).property.2.1).2
    up := fun n => fw (w n)
    down := fun n => gw (f (w n)) }
  exact stop run

end
end Tame.Level

end
