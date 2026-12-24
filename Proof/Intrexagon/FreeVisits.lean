module

public import Intrexagon.ShortTail

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u : Z}

def Unspanned (J : Camera) (K : Knot) (p l c r : ℝ) :=
  ∀ i ∈ Ioo l c, ∀ j ∈ Ioc c r, ¬ Force J K p j i

def ForwardAt (J : Camera) (K : Knot) (p l c : ℝ) :=
  ∃ i ∈ Ioo l c, Force J K p i c ∧ ∀ h ∈ Ioo l c, Force J K p c h → i < h

def MiddleWeak (J : Camera) (K : Knot) (p l c : ℝ) :=
  ∀ i ∈ Ioo l c, ¬ Force J K p c i ∧ ¬ Force J K p i c

def OuterWeak (J : Camera) (K : Knot) (p L l c R : ℝ) :=
  (∀ j ∈ wings L l c R, ¬ Force J K p j c) ∧
    ∃ x ∈ Ioc c R, ∀ j ∈ Ioo c x, ¬ Force J K p c j

def RightOrdinary (J : Camera) (K : Knot) (p L l c R : ℝ) :=
  (∀ j ∈ Ico L l, ¬ Force J K p j c) ∧
    (ForwardAt J K p l c ∨ MiddleWeak J K p l c ∨ OuterWeak J K p L l c R)

def Replaces (J : Camera) (K : Knot) (p L l t x r R : ℝ) :=
  ∃ c ∈ Ioo x r, Recut J K p L l t c r R ∧ RightOrdinary J K p L l c R

theorem Unspanned.forward (h : Unspanned J K p l i r)
    (mi : i ∈ Ioo l c) (cr : c ≤ r) (f : Force J K p i c) : ForwardAt J K p l c := by
  refine ⟨i,mi,f,?_⟩
  intro b mb g
  rcases lt_trichotomy b i with a|rfl|a
  · exact (h _ ⟨mb.1,a⟩ c ⟨mi.2,cr⟩ g).elim
  · exact (f.opposed g).elim
  exact a

variable (q : ShortOrdinary J K p L a l t r R)
variable (o : Tail J K p l t x r)
include q o

omit q in
theorem Tail.recut (mc : c ∈ Ioo x r) (h : Unspanned J K p l c r) :
    Recut J K p L l t c r R :=
  ⟨⟨o.bound.1.trans mc.1,mc.2.le⟩,
    fun _ m => o.clear _ ⟨mc.1.le.trans m.1,m.2⟩,fun i mi j mj b z => h i mi j mj ⟨b,z⟩⟩

theorem Tail.remote (mc : c ∈ Ioo x r) (mj : j ∈ Ico L l) : ¬ Force J K p j c :=
  fun z => q.noF j (Ico_subset_Icc_self mj) c ⟨o.bound.1.trans mc.1,mc.2⟩
    (z.forward (o.clear _ (Ioo_subset_Icc_self mc)).1)

theorem Tail.replace (mc : c ∈ Ioo x r) (h : Unspanned J K p l c r)
    (w : ForwardAt J K p l c ∨ MiddleWeak J K p l c ∨ OuterWeak J K p L l c R) :
    Replaces J K p L l t x r R :=
  ⟨c,mc,o.recut mc h,fun _ => o.remote q mc,w⟩

theorem Tail.incoming (no : ¬ Replaces J K p L l t x r R) (mc : c ∈ Ioo x r)
    (h : Unspanned J K p l c r) :
    ∃ i ∈ Ioo l c, Force J K p c i := by
  by_contra! z
  apply no
  apply o.replace q mc h
  by_cases a : ∃ i ∈ Ioo l c, Force J K p i c
  · obtain ⟨i,mi,b⟩ := a
    exact .inl ⟨i,mi,b,fun _ m y => (z _ m y).elim⟩
  exact .inr (.inl fun i mi => ⟨z _ mi,fun u => a ⟨i,mi,u⟩⟩)

theorem Tail.next_free (mc : c ∈ Ioo x r) (h : Unspanned J K p l c r)
    (miss : ∀ y ∈ Ioc c r, ¬ Force J K p y c)
    (mv : i ∈ Ioo c r) (f : Force J K p c i) : Unspanned J K p l i r := by
  intro j mj y my b
  rcases lt_trichotomy j c with jc|rfl|cj
  · exact h j ⟨mj.1,jc⟩ y ⟨mv.1.trans my.1,my.2⟩ b
  · exact miss _ ⟨mv.1.trans my.1,my.2⟩ b
  exact q.sur.guard q.tgt (q.tgt.lt.trans (o.bound.1.trans mc.1)).le cj mj.2 my.1
    (my.2.trans q.frame.right.le) f.1 b.1
    (o.clear _ ⟨(mc.1.trans mv.1).le,mv.2.le⟩).1 f.2 b.2

theorem Tail.outgoing (no : ¬ Replaces J K p L l t x r R) (mc : c ∈ Ioo x r)
    (h : Unspanned J K p l c r) (low : alt J K p c < alt J K p r) :
    ∃ j ∈ Ioo c r, Force J K p j c := by
  by_contra! z
  have miss (y) (my : y ∈ Ioc c r) : ¬ Force J K p y c := by
    rcases my.2.eq_or_lt with e|e
    · subst y
      exact fun u => low.not_gt u.1.lt
    exact z _ ⟨my.1,e⟩
  apply no
  have lc := q.lt.trans (o.bound.1.trans mc.1)
  by_cases w : ∃ i ∈ Ioo c r, Force J K p c i
  · obtain ⟨i,mi,f⟩ := w
    exact o.replace q ⟨mc.1.trans mi.1,mi.2⟩ (o.next_free q mc h miss mi f)
      (.inl (h.forward ⟨lc,mi.1⟩ mi.2.le f))
  refine o.replace q mc h (.inr (.inr ⟨?_,r,⟨mc.2,q.frame.right.le⟩,
    fun _ e u => w ⟨_,e,u⟩⟩))
  intro j mj u
  rcases mj with m|m
  · exact o.remote q mc m u
  rcases le_or_gt j r with a|a
  · exact miss _ ⟨m.1,a⟩ u
  have nr := (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1
  exact q.sur.guard q.tgt q.la (q.al.trans_lt lc) mc.2 a m.2 q.active.bond u.1 nr
    (q.active.ordinary nr) u.2

end
end Tame.Level

end
