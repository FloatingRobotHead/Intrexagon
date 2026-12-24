module

public import Intrexagon.GateLift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {f : ℝ → Strip} {L l t r R a i j e s p δ : ℝ} {v : Z} {M : Strip ≃ₜ Strip} {J : Camera}
  {K : Knot} {m : Mode}

def wings (L l r R : ℝ) : Set ℝ := Ico L l ∪ Ioc r R

structure PairFrame (f : ℝ → Strip) (L l r R : ℝ) : Prop where
  left : L < l
  gap : l < r
  right : r < R
  cont : ContinuousOn f (Icc L R)
  inj : InjOn f (Icc L R)
  thin : ∀ v, Thin f (Icc L R) v

def OpenLow (f : ℝ → Strip) (L l r R : ℝ) :=
  OpenMotion f L R (Ioo l r) (wings L l r R) ∅

theorem PairFrame.whole (h : PairFrame f L l r R) : L < R :=
  (h.left.trans h.gap).trans h.right

theorem PairFrame.moved (h : PairFrame f L l r R)
    (q : ∀ v, Thin (M ∘ f) (Icc L R) v) : PairFrame (M ∘ f) L l r R :=
  ⟨h.left,h.gap,h.right,M.continuous.comp_continuousOn h.cont,
    M.injective.injOn.comp h.inj (mapsTo_univ _ _),q⟩

theorem PairFrame.middle (h : PairFrame f L l r R) : Icc l r ⊆ Icc L R :=
  Icc_subset_Icc h.left.le h.right.le

theorem PairFrame.exterior (h : PairFrame f L l r R) : Icc L l ∪ Icc r R ⊆ Icc L R :=
  union_subset (Icc_subset_Icc le_rfl (h.gap.trans h.right).le)
    (Icc_subset_Icc (h.left.trans h.gap).le le_rfl)

theorem PairFrame.pieces (h : PairFrame f L l r R) :
    Pieces f (Icc L R) (Ioo l r) (wings L l r R) :=
  ⟨isCompact_Icc,h.cont,h.inj,Ioo_subset_Icc_self.trans h.middle,
    (union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self).trans h.exterior⟩

theorem PairFrame.edges (h : PairFrame f L l r R) :
    Tip.Edges (Icc L l ∪ Icc r R) l r := by
  rintro i (mi|mi)
  · refine ⟨L,l,h.left,subset_union_left,?_,fun _ => .inr rfl,
      fun e => (h.gap.not_ge (e ▸ mi.2)).elim⟩
    have w := gt_mem_nhds (mi.2.trans_lt h.gap)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds w] with x n t
    exact n.resolve_right fun z => t.not_ge z.1
  refine ⟨r,R,h.right,subset_union_right,?_,fun e => (h.gap.not_ge (e ▸ mi.1)).elim,
    fun _ => .inl rfl⟩
  have w := lt_mem_nhds (h.gap.trans_le mi.1)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds w] with x n t
  exact n.resolve_left fun z => t.not_ge z.2

theorem PairFrame.site (h : PairFrame f L l r R)
    (o : WholeBefore f (Ioo l r) (wings L l r R)) :
    Tip.DoubleSite f L R (Icc l r) (Icc L l ∪ Icc r R) l r := by
  have lg := h.gap
  refine ⟨⟨h.left,lg.trans h.right⟩,⟨h.left.trans lg,h.right⟩,lg.ne,
    ⟨isCompact_Icc,h.cont,h.inj,h.middle,h.exterior⟩,h.thin,isCompact_Icc,
    isCompact_Icc.union isCompact_Icc,
    ⟨left_mem_Icc.mpr lg.le,.inl (right_mem_Icc.mpr h.left.le)⟩,
    ⟨right_mem_Icc.mpr lg.le,.inr (left_mem_Icc.mpr h.right.le)⟩,
    fun _ _ => ⟨l,r,lg,Subset.rfl,self_mem_nhdsWithin,fun _ => .inl rfl,fun _ => .inr rfl⟩,
    h.edges,?_,?_,?_⟩
  · rintro i mi (n|n)
    · exact .inl (le_antisymm n.2 mi.1)
    exact .inr (le_antisymm mi.2 n.1)
  · intro i m
    simp only [mem_union,mem_Icc] at *
    grind
  intro i mi j mj
  apply o i ⟨mi.1.1.lt_of_ne mi.2.1.symm,mi.1.2.lt_of_ne mi.2.2⟩ j
  exact mj.1.imp (fun e => ⟨e.1,e.2.lt_of_ne mj.2.1⟩) (fun e => ⟨e.1.lt_of_ne mj.2.2.symm,e.2⟩)

theorem PairFrame.closed (h : PairFrame f L l r R) (o : OpenLow f L l r R) :
    Tip.CloseRanks f (Icc l r) (Icc L l ∪ Icc r R) := by
  apply Tip.CloseRanks.seq
  intro δ pos
  obtain ⟨M,a,s,_,y,q⟩ := o δ pos
  exact ⟨M,a,s,((h.moved q).site y).repair⟩

theorem PairFrame.movable (h : PairFrame (Chord.image J K p) L l r R)
    (o : OpenLow (Chord.image J K p) L l r R) : Movable J K p L l r R := by
  intro δ pos
  obtain ⟨M,a,s,v⟩ := h.closed o δ pos
  exact ⟨M,a,s,EitherOrder.three (.inl v)⟩

end
end Tame.Level

end
