module

public import Intrexagon.UpperSide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j u k x L l r R h : ℝ} {s : Bool} {m : Mode}
  {g : ℝ → ℝ}

structure Twins (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t r R : ℝ) : Prop where
  st : Stable J K p L t R
  sur : Survey J K p t m
  noF : Missing (StraddleF J K p m) L t R
  noB : Missing (StraddleB J K p m) L t R
  ll : L < l
  lt : l < t
  tr : t < r
  rr : r < R
  left : UpperCut J K p L l t
  right : UpperCut J K.back (-p) (backwards R) (backwards r) (backwards t)

theorem Twins.back (w : Twins J K p m L l t r R) :
    Twins J K.back (-p) m (backwards R) (backwards r) (backwards t) (backwards l)
      (backwards L) := by
  refine ⟨w.st.back,w.sur.back,?_,?_,back_order w.rr,back_order w.tr,
    back_order w.lt,back_order w.ll,w.right,?_⟩
  · intro i mi j mj e
    exact w.noB _ (reverse_ioc mj) _ (reverse_ico mi)
      (by simpa only [StraddleF,back_twice,neg_neg] using e)
  · intro i mi j mj e
    exact w.noF _ (reverse_ioc mj) _ (reverse_ico mi)
      (by simpa only [back_twice,neg_neg] using e.back)
  simpa only [back_twice,neg_neg,back_back] using w.left

theorem Twins.gap (w : Twins J K p m L l t r R) (mh : h ∈ Ioo l t)
    (one : k = 0 → t ∈ bothSet (signal J K p)) :
    NonflatGap (level J K p k) h r := by
  by_cases e : k = 0
  · rw [e,level_zero]
    exact gap_at (fun f => f.not_both (one e)) mh.2 w.tr
  exact ⟨t,⟨mh.2,w.tr⟩,fun y =>
    e ((((w.st.live t ⟨w.st.lt.le,w.st.tr.le⟩).level_iff.mp y).symm).trans (chosen_zero w.st.v))⟩

theorem Twins.left_test (w : Twins J K p m L l t r R) (mh : h ∈ Ioo l t)
    (sg : Signed m k) (y : ordinate J K p h = k) (one : k = 0 → t ∈ bothSet (signal J K p))
    (init : Initial (orients s (level J K p k)) h r)
    (ma : a ∈ Icc L l) (f : Bond J K p a h) :
    ¬ Access J K p k s a h := by
  by_cases gap : NonflatGap (level J K p k) h t
  · exact w.left.before w.st w.sur ma mh f sg y one (initial_restrict init w.tr.le gap)
  have ft := w.st.live t ⟨w.st.lt.le,w.st.tr.le⟩
  have e : k = 0 := (by_contra fun ne =>
    gap (gap_before_level ft mh.2 ((chosen_zero w.st.v).trans_ne (Ne.symm ne))))
  rw [e,level_zero] at gap
  have all := (w.st.lside h mh.2).resolve_left gap
  rw [Access,e,level_zero]
  exact flat_denies (w.st.flat_left all _ ⟨ma.1,ma.2.trans_lt w.lt⟩)
    (w.st.flat_left all _ ⟨(w.ll.trans mh.1).le,mh.2⟩)

theorem force_back (init : Initial (orients s (level J K p k)) h r)
    (rj : r ≤ j) (sg : Signed m k) (f : Bond J K p j h) (e : ordinate J K p h = k)
    (a : Access J K p k s j h) : StraddleB J K p m h j := by
  apply f.act e sg
  cases s with
  | true => exact .inl ⟨extend_initial init rj,a⟩
  | false => exact .inr ⟨extend_initial init rj,a⟩

theorem Twins.test (w : Twins J K p m L l t r R) (mh : h ∈ Ioo l t)
    (sg : Signed m k) (y : ordinate J K p h = k) (one : k = 0 → t ∈ bothSet (signal J K p))
    (init : Initial (orients s (level J K p k)) h r)
    (ma : a ∈ Icc L l ∪ Icc r R) (f : Bond J K p a h) :
    ¬ Access J K p k s a h := by
  rcases ma with x|x
  · exact w.left_test mh sg y one init x f
  exact fun g => w.noB _ ⟨(w.ll.trans mh.1).le,mh.2⟩ _ ⟨w.tr.trans_le x.1,x.2⟩
    (force_back init x.1 sg f y g)

end
end Tame.Level

end
