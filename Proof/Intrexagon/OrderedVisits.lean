module

public import Intrexagon.VisitRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {g : ℝ → Strip} {P : Set ℝ} {u v : Z}

structure PriorVisit (J : Camera) (K : Knot) (p L l i c r : ℝ) : Prop where
  time : i ∈ Ioo l c
  weak : Bond J K p i c ∧ ¬ OrdinaryFull J K p i c
  above : ∀ j ∈ BelowLeft J K p L l r, alt J K p j < alt J K p i
  buffer : ∃ k ∈ Ioo i c, Unspanned J K p l k r

theorem PriorVisit.lt_start (h : PriorVisit J K p L l i c r)
    (g : SplitGuard J K p L l b c y r R) : i < b := by
  obtain ⟨k,m,u⟩ := h.buffer
  exact m.1.trans_le (g.past k ⟨h.time.1.trans m.1,m.2⟩ u)

theorem PriorVisit.both (h : PriorVisit J K p L l i c r) (ll : L ≤ l)
    (g : SplitGuard J K p L l b c y r R) (bx : b ≤ x) (xc : x < c)
    (cz : c < z) (zy : z ≤ y) (high : ∀ j ∈ Icc x z, alt J K p i < alt J K p j) :
    ∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p x c) ∧
      proj J K p j ∉ interior (body J K p c z) := by
  have m : i ∈ Ico L b := ⟨ll.trans h.time.1.le,h.lt_start g⟩
  obtain ⟨w,v⟩ := g.halves bx zy
  exact (w _ _ xc Subset.rfl _ m (fun _ u => high _ ⟨u.1,u.2.trans cz.le⟩)).and
    (v _ _ cz Subset.rfl _ m (fun _ u => high _ ⟨xc.le.trans u.1,u.2⟩))

variable (q : ShortOrdinary J K p L a l t r R)
variable (o : Tail J K p l t x r)
include q o

theorem Tail.witness (no : ¬ Replaces J K p L l t x r R) {P : ℝ → Prop}
    (many : ∃ᶠ i in 𝓝 r, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r) :
    ∃ i, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r ∧
      ∀ᶠ c in 𝓝 r, LowVisit J K p x c r → Unspanned J K p l c r → PriorVisit J K p L l i c r := by
  have nr := (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1
  obtain ⟨i,⟨p',m,u⟩,h⟩ := (many.and_eventually (q.above_left nr)).exists
  obtain ⟨k,⟨_,v,g⟩,ik⟩ := (many.and_eventually (Ioi_mem_nhds m.1.2)).exists
  refine ⟨i,p',m,u,?_⟩
  filter_upwards [Ioi_mem_nhds v.1.2,
    (alt_ct q.active.bond.high).eventually (lt_mem_nhds m.2.2)] with c kc z mc uc
  have ic := lt_trans (show i < k from ik) (show k < c from kc)
  exact ⟨⟨q.lt.trans (o.bound.1.trans m.1.1),ic⟩,o.pair q no m u mc uc ic z,h,k,⟨ik,kc⟩,g⟩

theorem Tail.two_visits (no : ¬ Replaces J K p L l t x r R) {P : ℝ → Prop}
    (many : ∃ᶠ i in 𝓝 r, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r) :
    ∃ i, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r ∧
      ∃ᶠ c in 𝓝 r, P c ∧ LowVisit J K p x c r ∧ Unspanned J K p l c r ∧
        PriorVisit J K p L l i c r ∧ ∃ b y, SplitGuard J K p L l b c y r R := by
  obtain ⟨i,s,h,v,e⟩ := o.witness q no many
  refine ⟨i,s,h,v,(many.and_eventually e).mono ?_⟩
  rintro c ⟨⟨g,m,u⟩,w⟩
  exact ⟨g,m,u,w m u,o.split_guard q no m.1 u m.2.2⟩

omit q o in
theorem SplitGuard.shorten (g : SplitGuard J K p L l b c y r R)
    (h : PriorVisit J K p L l i c r) (ll : L ≤ l) (V : Set ℝ) (v : V ∈ 𝓝 c) :
    ∃ X Y : ℚ, c ∈ Ioo (X:ℝ) Y ∧ Icc (X:ℝ) Y ⊆ V ∩ Ioo b y ∧
      (∀ j ∈ Icc (X:ℝ) Y, alt J K p i < alt J K p j) ∧
      (∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p X c) ∧
         proj J K p j ∉ interior (body J K p c Y)) := by
  have w := inter_mem (inter_mem v (isOpen_Ioo.mem_nhds g.mid))
    ((alt_ct h.weak.1.high).eventually (lt_mem_nhds h.weak.1.lt))
  obtain ⟨a,d,⟨ac,cd⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp w
  obtain ⟨X,ax,xc⟩ := exists_rat_btwn ac
  obtain ⟨Y,cy,yd⟩ := exists_rat_btwn cd
  have inc := (Icc_subset_Ioo ax yd).trans s
  have big (j) (m : j ∈ Icc (X:ℝ) Y) : alt J K p i < alt J K p j := (inc m).2
  have xy := (xc.trans cy).le
  exact ⟨X,Y,⟨xc,cy⟩,fun _ m => (inc m).1,big,
    h.both ll g (inc (left_mem_Icc.mpr xy)).1.2.1.le xc cy
      (inc (right_mem_Icc.mpr xy)).1.2.2.le big⟩

end
end Tame.Level

end
