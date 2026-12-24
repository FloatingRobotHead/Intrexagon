module

public import Intrexagon.FlatOffender

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def otherSide (s : Bool) : Set Strip := {x | weight s * x.2.2 ≤ 0}

theorem other_closed (s : Bool) : IsClosed (otherSide s) :=
  isClosed_le (continuous_const.mul continuous_snd.snd) continuous_const

structure Aligned (J : Camera) (K : Knot) (p : ℝ) (s : Bool)
    (I : Set ℝ) (f : ℝ → Strip) : Prop where
  raw : ∃ g, LowerBy (Chord.image J K p) g I ∧
    ∀ i ∈ I, ordinate J K p i ≠ 0 → f i = g i
  side : ∀ i ∈ I, f i ∈ otherSide s ↔ ordinate J K p i = 0
  lift : ∀ i ∈ I, ∀ j ∈ I, (f j).1 < (f i).1 → (f i).2 = (f j).2 → Bond J K p j i
  depth : ∀ i ∈ I, ∀ j ∈ I, ordinate J K p i = 0 → ordinate J K p j = 0 →
    alt J K p j < alt J K p i → (f i).2.1 = (f j).2.1 →
      weight s * ((f j).2.2 - (f i).2.2) ≤ 0

variable {p i j t L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {I : Set ℝ} {s : Bool}
  {f : ℝ → Strip}

theorem uniform_ordinate (h : ¬ Minus (orients s (level J K p 0)) i)
    (a : front J K p i) : 0 ≤ weight s * ordinate J K p i := by
  have g := uniform_value h
  have w := (near_ordinate (k := 0) a).self_of_nhds
  cases s with
  | true =>
    simp only [weight,↓reduceIte,one_mul]
    exact not_lt.mp fun n => g.not_gt (w.2.mpr n)
  | false =>
    simp [orients] at g
    simp only [weight,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_nonneg]
    exact not_lt.mp fun n => g.not_gt (w.1.mpr n)

theorem Aligned.plain (h : LowerBy (Chord.image J K p) f I)
    (live : ∀ i ∈ I, front J K p i)
    (one : ∀ i ∈ I, 0 ≤ weight s * ordinate J K p i) : Aligned J K p s I f := by
  refine ⟨⟨f,h,fun _ _ _ => rfl⟩,?_,fun _ mi _ mj =>
    Bond.of_lower h mi mj (live _ mi) (live _ mj),?_⟩
  · intro i mi
    change weight s * (f i).2.2 ≤ 0 ↔ _
    rw [h.fixed mi]
    exact ⟨fun e => (mul_eq_zero.mp (le_antisymm e (one _ mi))).resolve_left (weight_ne s),
      fun e => by change weight s * ordinate J K p i ≤ 0; rw [e,mul_zero]⟩
  intro i mi j mj hi hj _ _
  rw [h.fixed mi,h.fixed mj]
  change weight s * (ordinate J K p j - ordinate J K p i) ≤ 0
  rw [hi,hj,sub_zero,mul_zero]

theorem Parted.aligned_right (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (v : Chosen J K p t) (e : ε = weight s) :
    Aligned J K p s (Icc t R) f := by
  subst ε
  have inc := Icc_subset_Icc_left (b := R) r.lt.le
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨q,ct,atf⟩ := u.right
    refine ⟨fun i => (alt J K p i - q (proj J K p i),proj J K p i),
      ⟨q,ct,fun _ _ => rfl⟩,?_⟩
    intro i mi n
    rw [atf _ mi,(r.shift_near (inc mi) (Or.inr n)).eq_of_nhds]
    rfl
  · intro i mi
    change weight s * (f i).2.2 ≤ 0 ↔ _
    rw [u.right.fixed mi]
    change weight s * shiftedY J K p t R (weight s) i ≤ 0 ↔ _
    by_cases y : ordinate J K p i = 0
    · have a := offset_nonneg J K p t R i
      simp only [shiftedY,y]
      cases s <;> simp [weight,a]
    have pos := (r.orientation u.sign (inc mi)).lt_of_ne
      (mul_ne_zero (weight_ne s) y).symm
    simp only [shiftedY,r.off_zero (inc mi) y,mul_zero,sub_zero,not_le.mpr pos,y]
  · intro i mi j mj lt eq
    rw [u.right.fixed mi,u.right.fixed mj] at eq
    exact ⟨r.live _ (inc mj),r.live _ (inc mi),(r.refines u.sign (inc mi) (inc mj) eq).symm,
      (u.right.before mj mi eq.symm).mp lt⟩
  intro i mi j mj hi hj lt x
  rw [u.right.fixed mi,u.right.fixed mj] at x ⊢
  have off := r.offset_pair v mi mj x (hi.trans hj.symm) lt
  change weight s * (shiftedY J K p t R (weight s) j - shiftedY J K p t R (weight s) i) ≤ 0
  cases s <;> simp [weight,shiftedY,hi,hj,off]

end
end Tame.Level

end
