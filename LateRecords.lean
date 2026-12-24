module

public import LateRecord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {rev : Bool}

namespace ScaleArray
variable (ready : A.Ready m) (no : ¬ Minor.HasCertificate K) (ne : A.I ≠ A.J)
include ready no ne

theorem Ready.axis (n : ℕ) (E : PlaneEquation A.P) :
    ∀ᶠ k in atTop, ∀ (b : Bool) (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if b ∧ j ≠ 5 then -1 else 1)
        (if ¬b ∧ i ≠ 0 then -1 else 1) i j z →
      A.mark z b < A.mark z (!b) →
        ¬ ArmEnd K E.H E.d A.I (!b) ∧ (MixedEnds A E b → A.LateRecord E b 1 i j z) := by
  refine eventually_all.mpr fun b => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply A.signed_tail m n E i j (if b ∧ j ≠ 5 then -1 else 1)
    (if ¬b ∧ i ≠ 0 then -1 else 1)
    (fun _ z => A.mark z b < A.mark z (!b) →
      ¬ ArmEnd K E.H E.d A.I (!b) ∧ (MixedEnds A E b → A.LateRecord E b 1 i j z))
  intro c ei ej
  obtain ⟨ht,pic⟩ := ready n c
  obtain ⟨v,st,pen⟩ := c.pentagon pic
  by_cases dir : v = b
  case neg =>
    filter_upwards [c.station_gap_late st] with k gap earlier
    have lt := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap
    cases v <;> cases b <;> first | exact (dir rfl).elim | exact (lt_asymm earlier lt).elim
  subst v
  have first : (if b then (if ¬b ∧ i ≠ 0 then (-1:ℝ) else 1)
      else (if b ∧ j ≠ 5 then -1 else 1)) = 1 := by cases b <;> simp
  have last : (if b then (if b ∧ j ≠ 5 then (-1:ℝ) else 1)
      else (if ¬b ∧ i ≠ 0 then -1 else 1)) = (if firstLabel b c.i c.j = 0 then 1 else -1) := by
    rw [ei,ej]
    have mir : ∀ k, mirrorLabel k = 0 ↔ k = 5 := by decide
    cases b <;> simp [firstLabel,mir,ite_not]
  have s := c.sample b ht pen
  rw [first,last] at s
  have away := s.block_start no (A.pin.right.outside A.pin.left ne.symm s.last)
  have pass := eventually_all.mpr (fun mix : MixedEnds A E b =>
    c.late_record mix no ht st pen one_ne_zero first last)
  rw [ei,ej] at pass
  exact pass.mono fun _ h _ => ⟨away,h⟩

theorem Ready.opposite (n : ℕ) (E : PlaneEquation A.P) (rev : Bool)
    (pos : ArmEnd K E.H E.d A.J (!rev)) :
    ∀ᶠ k in atTop, ∀ (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if rev then 1 else -1) (-(if rev then 1 else -1)) i j z →
      ¬ ArmEnd K (-E.H) (-E.d) A.J rev ∧ (MixedEnds A E rev → A.LateRecord E rev (-1) i j z) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply A.signed_tail m n E i j (if rev then 1 else -1)
    (-(if rev then 1 else -1)) (fun _ z => ¬ ArmEnd K (-E.H) (-E.d) A.J rev ∧
      (MixedEnds A E rev → A.LateRecord E rev (-1) i j z))
  intro c ei ej
  obtain ⟨ht,pic⟩ := ready n c
  obtain ⟨v,st,pen⟩ := c.pentagon pic
  have same : v = rev := by
    by_contra h
    have s := c.sample v ht pen
    have pair : FiveSample K A.I A.J E v (fiveTimes c.t v) (firstLabel v c.i c.j)
        (lastLabel v c.i c.j) 1 (-1) := by
      cases v <;> cases rev <;> first | exact (h rfl).elim | simpa using s
    have e : (!rev) = v := Bool.not_eq.mpr (Ne.symm h)
    exact pair.block_end no (A.pin.left.outside A.pin.right ne pair.first) (e ▸ pos)
  subst v
  have back : FiveSample K A.I A.J E.flip rev (fiveTimes c.t rev) (firstLabel rev c.i c.j)
      (lastLabel rev c.i c.j) 1 (-1) := by
    have s := (c.sample rev ht pen).flip
    cases rev <;> simpa using s
  have away := back.block_end no (A.pin.left.outside A.pin.right ne back.first)
  have pass := eventually_all.mpr (fun mix : MixedEnds A E rev =>
    c.late_record mix no ht st pen (neg_ne_zero.mpr one_ne_zero)
      (by cases rev <;> simp) (by cases rev <;> simp))
  rw [ei,ej] at pass
  exact pass.mono fun _ h => ⟨away,h⟩

end ScaleArray

namespace MixedEnds
variable (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K) (ready : A.Ready m)
include mix no ready

theorem axis_records (n : ℕ) :
    ∀ᶠ k in atTop, ∀ (b : Bool) (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if b ∧ j ≠ 5 then -1 else 1)
        (if ¬b ∧ i ≠ 0 then -1 else 1) i j z →
      A.mark z b < A.mark z (!b) → b = rev ∧ A.LateRecord E rev 1 i j z := by
  filter_upwards [ready.axis no mix.distinct n E] with k use b i j z s earlier
  obtain ⟨away,pass⟩ := use b i j z s earlier
  have e : b = rev := by
    by_contra h
    exact away ((Bool.not_eq.mpr h).symm ▸ mix.other)
  subst b
  exact ⟨rfl,pass mix⟩

end MixedEnds
end
end Tame.Ray.Box

end
