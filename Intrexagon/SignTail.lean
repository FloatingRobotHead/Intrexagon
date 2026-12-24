module

public import Intrexagon.AssignedSign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}
variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.second_test (lj : L ≤ j) (ji : j < i) (ih : i < x) (hy : x < y) (yr : y ≤ R)
    (v : Bond J K p j x) (b : Bond J K p y i) (ei : ordinate J K p i = k)
    (eh : ordinate J K p x = k) (w : Seen (level J K p k) s j i) :
    ¬ Available₂ (orients s (level J K p k)) j i x y := by
  have o : Ordered j i x y p := ⟨ji,ih,hy,yr.trans_lt q.tgt.rp,
    q.tgt.pl.trans_le (by gcongr)⟩
  obtain ⟨u,mu,z⟩ := w
  obtain ⟨_,ch⟩ := q.chosen
  intro a0
  have success : Success (orients s (level J K p k)) j i x y :=
    ⟨u,z,.inr (.inl ⟨mu.1,mu.2,a0⟩)⟩
  apply q.sur.absent
  apply ch.rules _ _ _ _ (b.link v o ei eh)
  cases s
  · exact .inr success
  exact .inl success

theorem AtRight.last_departure (mi : i ∈ Ioo l r) (my : y ∈ Ioc r R)
    (b : Bond J K p y i) (e : ordinate J K p i = k)
    (w : Seen (level J K p k) θ l i) (av : Access J K p k (!θ) a r)
    (z : Access J K p k θ y i) : Plus (orients θ (level J K p k)) y := by
  apply Or.resolve_right z
  intro v
  apply q.second_test q.la (q.al.trans_lt mi.1) mi.2 my.1 my.2 q.active.bond b e q.eq
    (w.widen q.al le_rfl)
  right
  refine ⟨v,?_⟩
  simpa only [Access,Far,orients_not,plus_neg,minus_neg] using av

theorem AtRight.suffix (mi : i ∈ Ioo l r) (my : y ∈ Icc r R)
    (b : Bond J K p y i) (e : ordinate J K p i = k)
    (w : Seen (level J K p k) θ l i) (z : Plus (orients θ (level J K p k)) y)
    (mx : x ∈ Ioo i r) (ex : ordinate J K p x = k) :
    ReadyLate J K p k L l θ x := by
  refine ⟨w.widen le_rfl mx.1.le,?_⟩
  intro j mj h a0
  exact q.second_test mj.1 (mj.2.trans_lt mi.1) mx.1 (mx.2.trans_le my.1) my.2 h b e ex
    (w.widen mj.2 le_rfl) (Or.inl ⟨z,a0⟩)

theorem AtRight.change (v : Labels J K p k L l t r R α duty)
    (mi : i ∈ Ioo l r) (my : y ∈ Icc r R) (b : Bond J K p y i)
    (e : ordinate J K p i = k) (u : Assigned t α duty i θ)
    (z : Plus (orients θ (level J K p k)) y) :
    ∃ d, Labels J K p k L l t r R α d ∧
      (∀ᶠ x in 𝓝 r, x < r → d x = some θ) ∧
      ∀ x s, Assigned t α d x s → Assigned t α duty x s ∨ (t < x ∧ s = θ) := by
  have w := q.before_hit v mi my b e u (.inl z)
  let d (x : ℝ) := if x ∈ Ioo (max t i) r then some θ else duty x
  have same (x) (n : x ∉ Ioo t r) : d x = none := by
    have h : x ∉ Ioo (max t i) r := fun y => n ⟨(le_max_left _ _).trans_lt y.1,y.2⟩
    rw [show d x = duty x from ite_eq_right h,v.late.off x n]
  have finalPart : ∀ᶠ x in 𝓝 r, x < r → d x = some θ := by
    filter_upwards [Ioi_mem_nhds (max_lt q.tr mi.2)] with x a0 h
    exact ite_eq_left (show x ∈ Ioo (max t i) r from ⟨a0,h⟩)
  refine ⟨d,⟨v.early,⟨same,?_⟩⟩,finalPart,?_⟩
  · intro x m h
    rcases lt_trichotomy i x with a0|rfl|a0
    · have hx := max_lt m.1 a0
      refine ⟨θ,?_,q.suffix mi my b e w z ⟨a0,m.2⟩ h⟩
      filter_upwards [Ioo_mem_nhds hx m.2] with a ma using ite_eq_left ma
    · have l0 := (u.resolve_left fun a => m.1.not_gt a.1).2
      obtain ⟨p0,r0⟩ := v.late.get m h l0
      refine ⟨θ,?_,r0⟩
      filter_upwards [p0] with a ha
      simp [d,ha]
    obtain ⟨s,g,r0⟩ := v.late.marked _ m h
    refine ⟨s,?_,r0⟩
    filter_upwards [g,Iio_mem_nhds a0] with a ha n
    have f : a ∉ Ioo (max t i) r := fun m => n.not_gt ((le_max_right _ _).trans_lt m.1)
    exact (ite_eq_right f).trans ha
  rintro x s (a0|⟨h,z⟩)
  · exact .inl (.inl a0)
  by_cases m : x ∈ Ioo (max t i) r
  · exact .inr ⟨h,Option.some.inj (z.symm.trans (ite_eq_left m))⟩
  exact .inl (.inr ⟨h,(show d x = duty x from ite_eq_right m).symm.trans z⟩)

end
end Tame.Level

end
