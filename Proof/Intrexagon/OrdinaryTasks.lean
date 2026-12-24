module

public import Intrexagon.FreeVisits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a c d i j x z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}

structure LastVisits (J : Camera) (K : Knot) (p L l t r R : ℝ) : Prop where
  short : ∃ a, ShortOrdinary J K p L a l t r R
  guard : ∃ a ∈ Ico L l, Force J K p a r
  before : ∀ j ∈ Icc L l, ∀ i ∈ Ioo t r, ordinate J K p i ≠ 0 → ¬ Force J K p j i
  last : ∃ x, Tail J K p l t x r ∧ ¬ Replaces J K p L l t x r R

structure OrdinaryEnds (J : Camera) (K : Knot) (p L l t r R : ℝ) : Prop where
  times : l < t ∧ t < r
  distinct : proj J K p l ≠ proj J K p r
  left : LeftOrdinary J K p l t r R
  right : ordinate J K p r ≠ 0 →
    RightOrdinary J K p L l r R ∨ LastVisits J K p L l t r R

def FinishEnds : Prop :=
  ∀ {J K p L l t r R f}, OrdinaryEnds J K p L l t r R →
    PreparedPair J K p L l t r R f → OpenLow f L l r R

variable (q : ShortOrdinary J K p L a l t r R)
include q

theorem ShortOrdinary.last_visits (nr : ordinate J K p r ≠ 0) (o : Tail J K p l t x r)
    (no : ¬ Replaces J K p L l t x r R) : LastVisits J K p L l t r R := by
  have al := q.al.lt_of_ne (by
    intro e
    exact q.distinct_ordinary (.inr nr) (e ▸ q.active.bond.same))
  refine ⟨⟨a,q⟩,⟨a,⟨q.la,al⟩,q.active.bond,q.active.ordinary nr⟩,?_,x,o,no⟩
  intro j mj i mi n g
  exact q.noF _ mj _ mi (g.forward n)

theorem ShortOrdinary.ends (n : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) :
    OrdinaryEnds J K p L l t r R ∨
      ∃ c, Recut J K p L l t c r R ∧ OrdinaryEnds J K p L l t c R := by
  have d := q.distinct_ordinary n
  have left := q.left_guard (c := r) ⟨q.tr,le_rfl⟩ q.left_force
    (fun _ m => (m.1.not_ge m.2).elim)
  by_cases nr : ordinate J K p r ≠ 0
  case neg => exact .inl ⟨⟨q.lt,q.tr⟩,d,left,fun h => (nr h).elim⟩
  obtain ⟨x,o⟩ := q.tail nr
  by_cases w : Replaces J K p L l t x r R
  case neg => exact .inl ⟨⟨q.lt,q.tr⟩,d,left,fun _ => .inr (q.last_visits nr o w)⟩
  obtain ⟨c,mc,u,v⟩ := w
  have dc := (u.clear _ (left_mem_Icc.mpr u.inside.2)).2.symm
  refine .inr ⟨c,u,⟨q.lt,u.inside.1⟩,dc,q.left_guard u.inside ?_
    (fun j mj => (u.clear _ (Ioc_subset_Icc_self mj)).2),fun _ => .inl v⟩
  intro h
  obtain ⟨d,md,g⟩ := o.first h
  exact ⟨d,⟨md.1,md.2.trans mc.1⟩,g⟩

omit q

variable (q' : NearShort J K p .plane L a l t r R)
include q'

theorem NearShort.ends (n : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) :
    OrdinaryEnds J K p L l t r R ∨
      ∃ c, Recut J K p L l t c r R ∧ OrdinaryEnds J K p L l t c R :=
  q'.ordinary_data.ends n

theorem NearShort.by_ends (v : MoveData J K p t .plane) (n : ordinate J K p l ≠ 0 ∨
    ordinate J K p r ≠ 0) (sg : SignedMiddle J K p .plane L l r R)
    (finish : FinishEnds) : Inward J K p L l t r R := by
  rcases q'.ends n with g|⟨c,u,g⟩
  · exact q'.inward v sg (fun _ _ => finish g)
  have a := u.signed q'.frame q'.tgt q'.lt sg
  have f := u.frame q'.frame q'.lt
  have z := a.finish (u.weak q'.weak) q'.tgt q'.sur v.sp v.dust f.left q'.lt u.inside.1 f.right
    (fun _ _ => finish g)
  obtain ⟨i,mi,j,mj,h⟩ := z
  exact ⟨i,mi,j,⟨mj.1,mj.2.trans u.inside.2⟩,h⟩

omit q' in
theorem after_ends (h : FinishEnds) : ThreeCases :=
  after_right fun {_ _ _ _ _ _ _ _ _} g v n s => g.by_ends v n s h

end
end Tame.Level

end
