module

public import Intrexagon.WeakRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level

variable {f : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip} {X : Set Z} {u : Z}
  {s t i j b e δ : ℝ} {M : Strip ≃ₜ Strip}

theorem interval_ranks (m : u ≠ (f b).2) :
    StableRank f (Icc s t) (Ico s b) u ∧ StableRank f (Icc s t) (Ioc b t) u := by
  have l : ∀ i ∈ visits f (Icc s t) u, i ≠ b :=
    fun _ y v => m (y.2.symm.trans (by rw [v]))
  constructor
  · intro i y
    rcases (l i y).lt_or_gt with k|k
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k)]
        with x a p using iff_of_true ⟨a.1,p⟩ ⟨y.1.1,k⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds k)] with x h
    exact iff_of_false (fun z => h.not_gt z.2) (fun z => k.not_gt z.2)
  intro i y
  rcases (l i y).lt_or_gt with k|k
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k)] with x h
    exact iff_of_false (fun z => h.not_gt z.1) (fun z => k.not_gt z.1)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds k)]
    with x a p using iff_of_true ⟨p,a.2⟩ ⟨k,y.1.2⟩

theorem split_ranks (h : SplitAt s b t P Q) (m : u ≠ (f b).2) :
    StableRank f (Icc s t) P u ∧ StableRank f (Icc s t) Q u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact interval_ranks m
  exact (interval_ranks m).symm

theorem split_disjoint (h : SplitAt s b t P Q) : Disjoint P Q := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact disjoint_left.mpr fun _ x y => x.2.not_gt y.1
  exact disjoint_left.mpr fun _ x y => x.1.not_gt y.2

theorem FramedErrors.open_motion (w : FramedErrors f (Icc s t) P Q)
    (h : HalfFrame f s b t e P Q F) (center : f e ∈ F → (f e).2 ∉ ErrorFootprint f P Q)
    (none : (f b).2 ∉ ErrorFootprint f P Q) : OpenMotion f s t P Q F := by
  refine w.clear_away (h.cut.1.trans h.cut.2) h.tk (split_disjoint h.div)
    h.thin h.closed (finite_singleton _) (disjoint_singleton_right.mpr none)
    (fun _ n => split_ranks h.div n) ?_
  intro v y i m u
  obtain rfl := h.locked i m.1 u
  exact center u (m.2.symm ▸ y)

theorem open_of_clear_cut (h : HalfFrame f s b t e P Q F) (w : WeakErrors f (Icc s t) P Q)
    (center : f e ∈ F → (f e).2 ∉ ErrorFootprint f P Q) (none : (f b).2 ∉ ErrorFootprint f P Q) :
    OpenMotion f s t P Q F := by
  exact w.framed.open_motion h center none

end
end Tame.Clear

end
