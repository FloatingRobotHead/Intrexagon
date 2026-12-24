module

public import Intrexagon.OrdinaryTasks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {I P Q D : Set ℝ} {u : Z}

def GermCover (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  ∀ x y, x < y → Icc x y ⊆ P → ∀ j ∈ Q,
    (∀ i ∈ Icc x y, alt J K p j < alt J K p i) →
    ∀ᶠ u in 𝓝 j, proj J K p u ∉ interior (body J K p x y)

theorem GermCover.side (h : GermCover J K p P Q) : CoveredSide J K p P Q :=
  fun x y xy sub j mj a => (h x y xy sub j mj a).self_of_nhds

theorem GermCover.shrink (h : GermCover J K p P Q) (a : I ⊆ P) (b : D ⊆ Q) :
    GermCover J K p I D :=
  fun x y xy sub j mj => h x y xy (sub.trans a) j (b mj)

theorem Target.germ_right (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (la : L ≤ a) (ar : a < r) (rr : r ≤ R)
    (q : StraddleF J K p .plane a r) (n : ordinate J K p r ≠ 0) :
    GermCover J K p (Icc a r) (Ioc r R) := by
  intro x y xy sub j mj above
  have h := sub (left_mem_Icc.mpr xy.le)
  have k := sub (right_mem_Icc.mpr xy.le)
  have sep : SeparateLevels J K p .plane r j :=
    fun y => (n (y.1.resolve_right (by intro e; cases e))).elim
  exact q.bond.exclusion (q.ordinary n) s.lines s.absent h.1 xy k.2 mj.1
    (mj.2.trans_lt w.rp) (w.pl.trans_le (add_le_add_left la _))
    (fun _ m => w.live _ (Icc_subset_Icc la rr (sub m)))
    (w.live _ ⟨la.trans (ar.trans mj.1).le,mj.2⟩) above sep

theorem Target.germ_left (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (ll : L ≤ l) (ld : l < d) (dr : d ≤ R)
    (q : StraddleB J K p .plane l d) (n : ordinate J K p l ≠ 0) :
    GermCover J K p (Icc l d) (Ico L l) := by
  have z := w.back.germ_right s.back (sub_le_sub_left dr _) (sub_lt_sub_left ld _)
    (sub_le_sub_left ll _) q.back ((back_ordinate _ _ _ _).trans_ne n)
  intro x y xy sub j mj above
  have m : Icc (backwards y) (backwards x) ⊆ Icc (backwards d) (backwards l) := by
    have X := sub (left_mem_Icc.mpr xy.le)
    have Y := sub (right_mem_Icc.mpr xy.le)
    exact Icc_subset_Icc (sub_le_sub_left Y.2 _) (sub_le_sub_left X.1 _)
  have high : ∀ i ∈ Icc (backwards y) (backwards x),
      alt J K.back (-p) (backwards j) < alt J K.back (-p) i := by
    intro i hi
    have y := above (backwards i) (by rw [← back_icc]; exact mem_image_of_mem _ hi)
    rw [← back_back i,alt,alt,back_ray,back_ray]
    exact y
  have e := z _ _ (sub_lt_sub_left xy _) m _ ⟨sub_lt_sub_left mj.2 _,sub_le_sub_left mj.1 _⟩ high
  filter_upwards [(back_cont.tendsto j).eventually e] with i hi
  rw [← back_body,← proj_backwards]
  exact hi

theorem GermCover.union (h : GermCover J K p P Q) (k : GermCover J K p P I) :
    GermCover J K p P (Q ∪ I) :=
  fun x y xy sub j mj => mj.elim (h x y xy sub j) (k x y xy sub j)

variable (q : ShortOrdinary J K p L a l t r R)
include q

theorem ShortOrdinary.guard_left (lb : l < b) (by' : b < y) (yr : y ≤ r)
    (f : Force J K p y b) (ny : ordinate J K p y ≠ 0) :
    GermCover J K p (Icc b y) (Ico L b) := by
  have n := f.1.on.symm.trans_ne ny
  exact q.tgt.germ_left q.sur (q.frame.left.trans lb).le by' (yr.trans q.frame.right.le) (f.B n) n

theorem ShortOrdinary.guard_right (nr : ordinate J K p r ≠ 0) :
    GermCover J K p (Icc l r) (Ioc r R) :=
  (q.tgt.germ_right q.sur q.la (q.al.trans_lt (q.lt.trans q.tr)) q.frame.right.le q.active nr).shrink
    (Icc_subset_Icc q.al le_rfl) Subset.rfl

variable (o : Tail J K p l t x r)
include o

theorem Tail.spanned (mc : c ∈ Ioo x r) (h : ¬ Unspanned J K p l c r) :
    ∃ b y, l < b ∧ c ∈ Ioo b y ∧ y ≤ r ∧ GermCover J K p (Icc b y) (wings L l r R) := by
  unfold Unspanned at h
  push Not at h
  obtain ⟨b,mb,y,my,f⟩ := h
  have n := (o.clear y ⟨(mc.1.trans my.1).le,my.2⟩).1
  have s := q.guard_left mb.1 (mb.2.trans my.1) my.2 f n
  have t := q.guard_right (o.clear r (right_mem_Icc.mpr o.bound.2.le)).1
  exact ⟨b,y,mb.1,⟨mb.2,my.1⟩,my.2,(s.shrink Subset.rfl
    (Ico_subset_Ico le_rfl mb.1.le)).union (t.shrink (Icc_subset_Icc mb.1.le my.2) Subset.rfl)⟩

structure SplitGuard (J : Camera) (K : Knot) (p L l b c y r R : ℝ) : Prop where
  lb : l < b
  mid : c ∈ Ioo b y
  yr : y < r
  left : GermCover J K p (Icc b c) (Ico L b)
  next : GermCover J K p (Icc c y) (Ico L c)
  whole : GermCover J K p (Icc b y) (Ioc r R)
  past : ∀ i ∈ Ioo l c, Unspanned J K p l i r → i ≤ b

theorem Tail.split_guard (no : ¬ Replaces J K p L l t x r R) (mc : c ∈ Ioo x r)
    (h : Unspanned J K p l c r) (low : alt J K p c < alt J K p r) :
    ∃ b y, SplitGuard J K p L l b c y r R := by
  obtain ⟨b,mb,f⟩ := o.incoming q no mc h
  obtain ⟨y,my,g⟩ := o.outgoing q no mc h low
  refine ⟨b,y,mb.1,⟨mb.2,my.1⟩,my.2,q.guard_left mb.1 mb.2 mc.2.le f
    (o.clear _ (Ioo_subset_Icc_self mc)).1,q.guard_left (mb.1.trans mb.2) my.1 my.2.le g
    (o.clear _ ⟨(mc.1.trans my.1).le,my.2.le⟩).1,
    (q.guard_right (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1).shrink
      (Icc_subset_Icc mb.1.le my.2.le) Subset.rfl,?_⟩
  intro i mi z
  exact le_of_not_gt (fun bi => z b ⟨mb.1,bi⟩ c ⟨mi.2,mc.2.le⟩ f)

theorem Tail.weak_pair (no : ¬ Replaces J K p L l t x r R) (mc : c ∈ Ioo x r)
    (h : Unspanned J K p l c r) (mi : i ∈ Ioo l c) (hi : Unspanned J K p l i r)
    (b : Bond J K p i c) : ¬ OrdinaryFull J K p i c :=
  fun f => no (o.replace q mc h (.inl (hi.forward mi mc.2.le ⟨b,f⟩)))

omit q o in
theorem SplitGuard.halves (g : SplitGuard J K p L l b c y r R) {y' : ℝ} (bi : b ≤ i) (ys : y' ≤ y) :
    GermCover J K p (Icc i c) (Ico L b) ∧ GermCover J K p (Icc c y') (Ico L b) :=
  ⟨g.left.shrink (Icc_subset_Icc bi le_rfl) Subset.rfl,
    g.next.shrink (Icc_subset_Icc le_rfl ys) (Ico_subset_Ico le_rfl g.mid.1.le)⟩

end
end Tame.Level

end
