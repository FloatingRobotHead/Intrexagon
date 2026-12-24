module

public import Intrexagon.MiddleFrame
public import Intrexagon.Framed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {f g : ℝ → Strip} {L l t r R a b d i j e s δ : ℝ} {u v : Z} {M : Strip ≃ₜ Strip}
  {m : Mode}

theorem middle_disjoint (L l r R : ℝ) : Disjoint (Ioo l r) (wings L l r R) :=
  disjoint_left.mpr fun _ a b => b.elim (fun y => a.1.not_gt y.2) (fun y => a.2.not_gt y.1)

theorem PairFrame.cuts (h : PairFrame f L l r R) :
    l ∈ Icc L R ∧ r ∈ Icc L R :=
  ⟨h.middle (left_mem_Icc.mpr h.gap.le),h.middle (right_mem_Icc.mpr h.gap.le)⟩

theorem PairFrame.joints (h : PairFrame f L l r R) :
    ∀ x ∈ ({l,r} : Set ℝ), x ∈ closure (Ioo l r) ∩ closure (wings L l r R) := by
  rw [closure_Ioo h.gap.ne,wings,closure_union,closure_Ico h.left.ne,closure_Ioc h.right.ne]
  rintro x (e|e)
  · subst x
    exact ⟨left_mem_Icc.mpr h.gap.le,.inl (right_mem_Icc.mpr h.left.le)⟩
  rw [mem_singleton_iff] at e
  subst x
  exact ⟨right_mem_Icc.mpr h.gap.le,.inr (left_mem_Icc.mpr h.right.le)⟩

theorem middle_ranks (n : u ∉ ({(f l).2,(f r).2} : Set Z)) :
    StableRank f (Icc L R) (Ioo l r) u ∧ StableRank f (Icc L R) (wings L l r R) u := by
  obtain ⟨a,b⟩ := interval_ranks (s := L) (t := R) (f := f) (b := l)
    (show u ≠ (f l).2 from fun x => n (Or.inl x))
  obtain ⟨c,d⟩ := interval_ranks (s := L) (t := R) (f := f) (b := r)
    (show u ≠ (f r).2 from fun x => n (Or.inr x))
  constructor
  · intro i m
    filter_upwards [self_mem_nhdsWithin,b i m,c i m] with j w v z
    exact ⟨fun t => ⟨(v.mp ⟨t.1,w.2⟩).1,(z.mp ⟨w.1,t.2⟩).2⟩,
      fun t => ⟨(v.mpr ⟨t.1,m.1.2⟩).1,(z.mpr ⟨m.1.1,t.2⟩).2⟩⟩
  intro i m
  filter_upwards [a i m,d i m] with j v z using or_congr v z

theorem PairFrame.framed (h : PairFrame f L l r R)
    (w : FramedErrors f (Icc L R) (Ioo l r) (wings L l r R))
    (cl : (f l).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R))
    (cr : (f r).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R)) : OpenLow f L l r R := by
  let X : Set Z := {(f l).2,(f r).2}
  have dis : Disjoint (ErrorFootprint f (Ioo l r) (wings L l r R)) X :=
    disjoint_left.mpr fun _ h m => m.elim (fun e => cl (e ▸ h))
      (fun e => cr ((mem_singleton_iff.mp e) ▸ h))
  exact w.clear_away h.whole h.pieces (middle_disjoint _ _ _ _)
    h.thin isClosed_empty ((finite_singleton _).insert _) dis (fun _ n => middle_ranks n)
    (fun _ _ _ _ m => m.elim)

theorem PairFrame.clear (h : PairFrame f L l r R)
    (w : WeakErrors f (Icc L R) (Ioo l r) (wings L l r R))
    (cl : (f l).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R))
    (cr : (f r).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R)) : OpenLow f L l r R := by
  exact h.framed w.framed cl cr

theorem OpenLow.seq (a : ∀ ε > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M ε ∧
    OpenLow (M ∘ f) L l r R) : OpenLow f L l r R := by
  intro δ pos
  obtain ⟨M,v,s,h⟩ := a _ (half_pos pos)
  obtain ⟨N,w,y,_,o,q⟩ := h _ (half_pos pos)
  exact ⟨M.trans N,v.trans w,small_pair s y,fun _ m => m.elim,o,q⟩

end
end Tame.Level

end
