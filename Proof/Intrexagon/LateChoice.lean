module

public import Intrexagon.LateVisit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D V : Set ℝ} {u v : Z}

variable (h : Late J K p L a l t x c r R f)
include h

theorem Late.overlap (g : SplitGuard J K p L l b c y r R)
    (mc : c ∈ Ioo i j) (s : Icc i j ⊆ V ∩ Ioo b y)
    (d : Room J K p L l c r R V)
    (over : (interior (body J K p i c) ∩ interior (body J K p c j)).Nonempty) :
    Removable f L l r R c := by
  have ij := mc.1.trans mc.2
  have bi := (s (left_mem_Icc.mpr ij.le)).2.1.le
  have jy := (s (right_mem_Icc.mpr ij.le)).2.2.le
  have s' : Icc i j ⊆ V := s.trans inter_subset_left
  have sl : Icc i c ⊆ Icc i j := Icc_subset_Icc le_rfl mc.2.le
  have sr : Icc c j ⊆ Icc i j := Icc_subset_Icc mc.1.le le_rfl
  have all := d.guard s' g.whole ij (Icc_subset_Icc bi jy) Subset.rfl subset_union_right
  obtain ⟨u,v⟩ := g.halves bi jy
  have lo : Ico L l ⊆ Ico L b := Ico_subset_Ico le_rfl g.lb.le
  have a1 := d.guard (sl.trans s') u mc.1 Subset.rfl lo subset_union_left
  have a2 := d.guard (sr.trans s') v mc.2 Subset.rfl lo subset_union_left
  have cv : Convex ℝ (body J K p i c) := convex_convexHull ℝ _
  have cv' : Convex ℝ (body J K p c j) := convex_convexHull ℝ _
  refine h.removable (isOpen_interior.union isOpen_interior)
    (union_subset_union interior_subset interior_subset) (separates_union cv cv' over)
    ?_ ⟨?_,.inl ?_⟩
  · filter_upwards [Icc_mem_nhds mc.1 mc.2] with w m
    exact (le_total w c).imp (fun e => in_body _ _ _ ⟨m.1,e⟩) (fun e => in_body _ _ _ ⟨e,m.2⟩)
  · intro w mw e l
    filter_upwards [all w mw e l] with z n
    exact fun m => m.elim
      (fun b => n (interior_mono (convexHull_mono (image_mono sl)) b))
      (fun b => n (interior_mono (convexHull_mono (image_mono sr)) b))
  intro w mw e l
  filter_upwards [a1 w mw e l,a2 w mw e l] with z n k using fun m => m.elim n k

theorem Late.by_prior {A D : ℝ} (g : PriorVisit J K p L l i c r)
    (mc : c ∈ Ioo A D) (s : Icc A D ⊆ V)
    (d : Room J K p L l c r R V)
    (miss : ∀ᶠ j in 𝓝[>] i, proj J K p j ∉ interior (body J K p A D)) :
    Removable f L l r R c := by
  refine h.whole mc s d (.inr ?_)
  intro j mj e l
  have nj := h.short.frame.pieces.last (.inl mj)
  have n := (congrArg Prod.snd g.weak.1.same).trans_ne
    (h.tail.clear _ (Ioo_subset_Icc_self h.low.1)).1
  have b : Bond J K p j i := ⟨h.short.tgt.live _ nj,g.weak.1.low,
    e.trans (g.weak.1.same.trans h.low.2.1).symm,
    g.above _ ⟨Ico_subset_Icc_self mj,e,(l.trans h.low.2.2).le⟩⟩
  have big := h.thick mc ((s.trans d.1).trans h.short.frame.pieces.first)
  by_contra no
  exact h.short.three h.data.dust nj g.weak.1 b n (convex_convexHull ℝ _) big
    ((eventually_mem_set.mpr (Icc_mem_nhds mc.1 mc.2)).mono fun _ m => in_body _ _ _ m)
    ((not_frequently.mp no).mono fun _ a => not_not.mp a) miss

end
end Tame.Level

end
