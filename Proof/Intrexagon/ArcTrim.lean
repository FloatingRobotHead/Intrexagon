module

public import Intrexagon.ArcCut

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S U : Set Space} {a b u v t l r : ℝ}
  {I O A B L P : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut

abbrev reduced (H : Space ≃ₜ R3) (d e : Plane → R3) (M : Set R3) :=
  H ⁻¹' shell d e M

structure Trim (K : Knot) (H : Space ≃ₜ R3) (S : Set Space)
    (I O L P : Set Sphere) (a b : ℝ) (d e : Plane → R3) (M : Set R3) : Prop where
  old : Cell K H S I O a b
  cut : Sleeve (H '' range K.curve) (H '' S) (H '' (OnePoint.some ⁻¹' closure O))
    (H (K.curve a)) (H (K.curve b)) d e M
  small : Cell K H (reduced H d e M) L P a b

namespace Trim
variable (q : Trim K H S I O L P a b d e M)
include q

theorem rim : surface (reduced H d e M) ∩ closure O = pane H d ∪ pane H e := by
  have pre : place H ⁻¹' closure O = H '' (OnePoint.some ⁻¹' closure O) := by
    ext z
    change H.symm z ∈ (OnePoint.some ⁻¹' closure O) ↔ _
    exact ⟨fun i => ⟨_,i,H.apply_symm_apply _⟩,by rintro ⟨x,h,rfl⟩; rwa [H.symm_apply_apply]⟩
  rw [reduced,placed,← image_inter_preimage,pre,q.cut.meet,image_union]

theorem on_surface : pane H d ∪ pane H e ⊆ surface S := by
  rw [← place_image H S,← image_union]
  exact image_mono (union_subset q.cut.front q.cut.back)

theorem guard : O ⊆ P := by
  obtain ⟨t,m,n⟩ := exists_between q.old.short
  have g : t ∈ Ioo b (a+1) := ⟨m,n⟩
  exact q.small.split.swap.fills q.old.split.right.connected
    (disjoint_left.mpr fun _ h t => disjoint_left.mp q.old.split.swap.miss h
      (q.on_surface (q.rim.subset ⟨t,subset_closure h⟩))) ⟨_,q.old.rest g,q.small.rest g⟩

theorem sub : L ⊆ I := q.old.split.rev q.small.split q.guard

theorem meet : closure L ∩ closure O = pane H d ∪ pane H e := by
  rw [q.small.split.left.edge,union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp (show Disjoint L (closure O) from
      disjoint_left.mpr fun _ i j => q.old.split.swap.opposite.subset j (q.sub i)),empty_union,q.rim]

theorem outer : ∃ N, Capped (H '' S) N d e ∧ IsClosed N ∧
    N ∩ M = seam d ∪ seam e := by
  obtain ⟨N,h,z⟩ := q.cut.outer
  have le : N ∩ M ⊆ seam d ∪ seam e :=
    fun _ k => q.cut.rim ⟨k.2,q.cut.side.sub (h.wall k.1)⟩
  have t : seam d ⊆ N ∩ M := subset_inter (h.front.symm.subset.trans inter_subset_right)
    (q.cut.new.front.symm.subset.trans inter_subset_right)
  have u : seam e ⊆ N ∩ M := subset_inter (h.rear.symm.subset.trans inter_subset_right)
    (q.cut.new.rear.symm.subset.trans inter_subset_right)
  exact ⟨N,h,z,le.antisymm (union_subset t u)⟩

theorem bounds {x : Space} (p : 0 < r) (n : b < t) (j : t < a+1)
    (k : K.curve t ∉ ball x r) (m : shell d e M ⊆ H '' ball x r) :
    closure L ⊆ capAt x r := by
  have f : surface (reduced H d e M) ⊆ capAt x r :=
    image_mono (fun _ i => H.injective.mem_set_image.mp (m i))
  have g : onK K t ∉ capAt x r := mt OnePoint.coe_injective.mem_set_image.mp k
  have l := q.small.split.swap.fills (solid_complement x p)
    (disjoint_left.mpr fun _ n m => n (f m)) ⟨_,g,q.small.rest (show t ∈ Ioo b (a+1) from ⟨n,j⟩)⟩
  rw [q.small.split.opposite]
  exact compl_subset_comm.mp l

end Trim

end
end Tame.Subdivision

end
