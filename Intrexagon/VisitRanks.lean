module

public import Intrexagon.VisitHulls

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x z L l r R : ℝ} {m : Mode} {u : Z}

def LowVisit (J : Camera) (K : Knot) (p x c r : ℝ) :=
  c ∈ Ioo x r ∧ proj J K p c = proj J K p r ∧ alt J K p c < alt J K p r

def BelowLeft (J : Camera) (K : Knot) (p L l r : ℝ) :=
  {j ∈ Icc L l | proj J K p j = proj J K p r ∧ alt J K p j ≤ alt J K p r}

variable (q : ShortOrdinary J K p L a l t r R)
include q

theorem ShortOrdinary.below_compact : IsCompact (BelowLeft J K p L l r) := by
  have li := Icc_subset_Icc (le_refl L) ((q.lt.trans q.tr).trans q.frame.right).le
  have a := (q.tgt.cont_proj.mono li).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := proj J K p r))
  have b := (q.tgt.cont_alt.mono li).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Iic (a := alt J K p r))
  refine (isCompact_Icc (a := L) (b := l)).of_isClosed_subset ?_ (fun _ h => h.1)
  convert a.inter b using 1
  ext
  simp [BelowLeft,and_assoc,and_left_comm,and_comm]

theorem ShortOrdinary.below_guard (nr : ordinate J K p r ≠ 0) (m : j ∈ BelowLeft J K p L l r) :
    j ∈ Ico L l ∧ Bond J K p j r := by
  have h := m.1.2.trans_lt (q.lt.trans q.tr)
  have u := q.tgt.live _ ⟨m.1.1,h.le.trans q.frame.right.le⟩
  refine ⟨⟨m.1.1,m.1.2.lt_of_ne ?_⟩,u,q.active.bond.high,m.2.1,
    m.2.2.lt_of_ne (q.tgt.diff_alt q.sur.faithful m.1.1 h q.frame.right.le m.2.1)⟩
  rintro rfl
  exact q.distinct_ordinary (.inr nr) m.2.1

theorem ShortOrdinary.above_left (nr : ordinate J K p r ≠ 0) :
    ∀ᶠ i in 𝓝 r, ∀ j ∈ BelowLeft J K p L l r, alt J K p j < alt J K p i := by
  have m : a ∈ BelowLeft J K p L l r := ⟨⟨q.la,q.al⟩,q.active.bond.same,q.active.bond.lt.le⟩
  have inc : BelowLeft J K p L l r ⊆ Icc L R :=
    fun _ h => ⟨h.1.1,h.1.2.trans ((q.lt.trans q.tr).trans q.frame.right).le⟩
  obtain ⟨j,mj,hi⟩ := q.below_compact.exists_isMaxOn ⟨_,m⟩ (q.tgt.cont_alt.mono inc)
  have s := (q.below_guard nr mj).2.lt
  filter_upwards [(alt_ct q.active.bond.high).eventually (lt_mem_nhds s)] with i z k mk
  exact (hi mk).trans_lt z

variable (o : Tail J K p l t x r)
include o

theorem Tail.early_left (h : LowVisit J K p x c r) :
    ∀ j ∈ BelowLeft J K p L l r, alt J K p j < alt J K p c →
      Bond J K p j c ∧ ¬ OrdinaryFull J K p j c := by
  intro j mj low
  have z := q.below_guard (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1 mj
  have lc := q.lt.trans (o.bound.1.trans h.1.1)
  have b : Bond J K p j c :=
    ⟨z.2.low,q.tgt.live _ ⟨(q.frame.left.trans lc).le,(h.1.2.trans q.frame.right).le⟩,
      z.2.same.trans h.2.1.symm,low⟩
  exact ⟨b,fun a => o.remote q h.1 z.1 ⟨b,a⟩⟩

theorem Tail.pair (no : ¬ Replaces J K p L l t x r R)
    (hi : LowVisit J K p x i r) (ui : Unspanned J K p l i r)
    (hc : LowVisit J K p x c r) (uc : Unspanned J K p l c r)
    (ic : i < c) (z : alt J K p i < alt J K p c) :
    Bond J K p i c ∧ ¬ OrdinaryFull J K p i c := by
  have li := q.lt.trans (o.bound.1.trans hi.1.1)
  have le := (q.frame.left.trans li).le
  have cr := (hc.1.2.trans q.frame.right).le
  have b : Bond J K p i c :=
    ⟨q.tgt.live _ ⟨le,ic.le.trans cr⟩,q.tgt.live _ ⟨le.trans ic.le,cr⟩,
      hi.2.1.trans hc.2.1.symm,z⟩
  exact ⟨b,o.weak_pair q no hc.1 uc ⟨li,ic⟩ ui b⟩

end
end Tame.Level

end
