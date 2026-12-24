module

public import Intrexagon.LateChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j x y z L l r R : ℝ} {f g : ℝ → Strip}
  {V : Set ℝ} {v : Z}

theorem ShortOrdinary.no_twins (h : ShortOrdinary J K p L a l t r R) (d : Graph.CleanPlane J K p) :
    Graph.NoTwins J K p (Icc L R) := by
  obtain ⟨m,n,rfl,rfl⟩ := h.bounds
  exact d.corners m n

theorem Late.corner (h : Late J K p L a l t x c r R f) (w : Graph.Corner J K p c) :
    Removable f L l r R c := by
  obtain ⟨m,n,ne,y⟩ := w
  obtain ⟨V,v,g⟩ := h.window
  change Room J K p L l c r R V at g
  obtain ⟨i,j,mc,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem v y)
  obtain ⟨i',ii,ic⟩ := exists_between mc.1
  obtain ⟨j',cj,jj⟩ := exists_between mc.2
  have inc := (Icc_subset_Ioo ii jj).trans s
  refine h.whole ⟨ic,cj⟩ (inc.trans inter_subset_left) g (.inr ?_)
  intro z mz e l
  have mc := h.short.frame.pieces.first h.mid
  have m0 := h.short.frame.pieces.last (.inl mz)
  have b : Bond J K p z c := ⟨h.short.tgt.live _ m0,h.short.tgt.live _ mc,
    e.trans h.low.2.1.symm,l⟩
  by_contra q
  refine h.short.no_twins h.data.dust m n ne b (h.tail.clear _ (Ioo_subset_Icc_self h.low.1)).1
    m0 mc (y.filter_mono nhdsWithin_le_nhds) ?_
  let S := {x | Graph.form m n (proj J K p c) ≤ Graph.form m n x}
  have cv : Convex ℝ S := convex_halfSpace_ge (Graph.form m n).isLinear _
  have sub : body J K p i' j' ⊆ S := convexHull_min (by
    rintro _ ⟨i,mi,rfl⟩
    exact (inc mi).2) cv
  exact (not_frequently.mp q).mono fun _ v => sub (not_not.mp v)

end
end Tame.Level

end
