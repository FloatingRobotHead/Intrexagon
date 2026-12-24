module

public import Intrexagon.Recut

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}

def Force (J : Camera) (K : Knot) (p i j : ℝ) :=
  Bond J K p i j ∧ OrdinaryFull J K p i j

theorem Force.B (z : Force J K p i j) (n : ordinate J K p j ≠ 0) :
    StraddleB J K p .plane j i := z.1.ordinary n z.2

theorem Force.forward (z : Force J K p i j) (n : ordinate J K p j ≠ 0) :
    StraddleF J K p .plane i j :=
  z.1.back.ordinary ((back_ordinate _ _ _ _).trans_ne n) (ordinary_back z.2)

theorem Force.opposed (z : Force J K p i j) : ¬ Force J K p j i :=
  fun w => z.1.lt.not_gt w.1.lt

def LeftOrdinary (J : Camera) (K : Knot) (p l t c R : ℝ) :=
  ordinate J K p l ≠ 0 →
    ∃ d ∈ Ico t c, Force J K p d l ∧
      (∀ i ∈ Ioo l c, Force J K p l i → i < d) ∧ (∀ j ∈ Ioc c R, ¬ Force J K p j l)

structure Tail (J : Camera) (K : Knot) (p l t x r : ℝ) : Prop where
  bound : x ∈ Ioo t r
  clear : ∀ j ∈ Icc x r, ordinate J K p j ≠ 0 ∧ proj J K p j ≠ proj J K p l
  first : ordinate J K p l ≠ 0 → ∃ d ∈ Ico t x, Force J K p d l

variable (q : NearShort J K p .plane L a l t r R)
include q

theorem NearShort.distinct_ordinary (h : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) :
    proj J K p l ≠ proj J K p r := by
  intro e
  have n : ordinate J K p l ≠ 0 := h.elim id (fun n => (congrArg Prod.snd e).trans_ne n)
  rcases q.distinct.resolve_left (fun y => y e) with z|⟨z,_⟩
  · exact n z.1
  exact n (z.on q.arc.v)

theorem NearShort.left_force (h : ordinate J K p l ≠ 0) :
    ∃ d ∈ Ico t r, Force J K p d l := by
  rcases q.before with ⟨d,md,z⟩|a
  · exact ⟨d,md,z.bond,z.ordinary h⟩
  exact (h (by
    apply (q.tgt.live _ q.frame.cuts.1).level_iff.mp
    rw [level_zero]
    exact (a _ ⟨q.frame.left.le,q.lt⟩).self_of_nhds)).elim

structure ShortOrdinary (J : Camera) (K : Knot) (p L a l t r R : ℝ) : Prop where
  tgt : Target J K p L t R
  sur : OrdinaryBase J K p
  frame : PairFrame (Chord.image J K p) L l r R
  lt : l < t
  tr : t < r
  la : L ≤ a
  al : a ≤ l
  active : StraddleF J K p .plane a r
  noF : ∀ i ∈ Icc L l, ∀ j ∈ Ioo t r, ¬ StraddleF J K p .plane i j
  noB : ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p .plane i j
  bounds : ∃ x y : ℚ, L = (x:ℝ) ∧ R = (y:ℝ)
  distinct_ordinary : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0 →
    proj J K p l ≠ proj J K p r
  left_force : ordinate J K p l ≠ 0 → ∃ d ∈ Ico t r, Force J K p d l
  center : ordinate J K p l ≠ 0 → ¬ Force J K p l t

theorem NearShort.ordinary_data : ShortOrdinary J K p L a l t r R :=
  ⟨q.tgt,q.sur.base,q.frame,q.lt,q.tr,q.la,q.al,q.active,q.noF,q.noB,q.arc.bounds,
    q.distinct_ordinary,q.left_force,fun n z => n (z.1.on.trans q.center)⟩

omit q

variable (o : ShortOrdinary J K p L a l t r R)
include o

theorem ShortOrdinary.left_end (n : ordinate J K p l ≠ 0) (mi : i ∈ Ioo l r)
    (md : d ∈ Ico t r) (h : Force J K p l i) : i < d := by
  rcases lt_trichotomy i t with a|a|a
  · exact a.trans_le md.1
  · subst i
    exact (o.center n h).elim
  exact (o.noF _ (right_mem_Icc.mpr o.frame.left.le) _ ⟨a,mi.2⟩
    (h.forward (h.1.on.symm.trans_ne n))).elim

theorem ShortOrdinary.left_guard (c0 : c ∈ Ioc t r)
    (h : ordinate J K p l ≠ 0 → ∃ d ∈ Ico t c, Force J K p d l)
    (away : ∀ j ∈ Ioc c r, proj J K p j ≠ proj J K p l) : LeftOrdinary J K p l t c R := by
  intro n
  obtain ⟨d,md,g⟩ := h n
  refine ⟨d,md,g,fun _ m => o.left_end n (Ioo_subset_Ioo le_rfl c0.2 m)
    ⟨md.1,md.2.trans_le c0.2⟩,?_⟩
  intro j mj f
  rcases le_total r j with rj|jr
  · exact o.noB _ ⟨le_rfl,o.lt⟩ _ ⟨rj,mj.2⟩ (f.B n)
  exact away _ ⟨mj.1,jr⟩ f.1.same

theorem ShortOrdinary.tail (nr : ordinate J K p r ≠ 0) : ∃ x, Tail J K p l t x r := by
  have e : ∀ᶠ x in 𝓝 r, ordinate J K p l ≠ 0 → ∃ d ∈ Ico t x, Force J K p d l := by
    by_cases n : ordinate J K p l ≠ 0
    · obtain ⟨d,md,h⟩ := o.left_force n
      filter_upwards [Ioi_mem_nhds md.2] with x u _ using ⟨d,⟨md.1,u⟩,h⟩
    exact Eventually.of_forall fun _ h => (n h).elim
  have u := view_ct (o.tgt.live _ o.frame.cuts.2)
  have diff := (o.distinct_ordinary (.inr nr)).symm
  have g : ∀ᶠ y in 𝓝 r, ordinate J K p y ≠ 0 ∧ proj J K p y ≠ proj J K p l :=
    (u.snd.eventually_ne nr).and (u.eventually_ne diff)
  obtain ⟨d,b,⟨dr,rb⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (g.and e)
  obtain ⟨x,h,xr⟩ := exists_between (max_lt o.tr dr)
  obtain ⟨tx,dx⟩ := max_lt_iff.mp h
  exact ⟨x,⟨tx,xr⟩,fun j m => (s (Icc_subset_Ioo dx rb m)).1,
    (s (show x ∈ Ioo d b from ⟨dx,xr.trans rb⟩)).2⟩

end
end Tame.Level

end
