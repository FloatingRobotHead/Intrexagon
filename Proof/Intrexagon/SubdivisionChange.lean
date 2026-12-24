module

public import Intrexagon.SubdivisionFence

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S U W : Set Space} {a b u v t l r : ℝ}
  {I O L R P Q : Set Sphere} {M : Set R3} {d e f : Plane → R3}
open Tame.Cut
open Poly
variable {h k i j : Plane → R3} {x : R3}
attribute [local instance] Double.metric

theorem pre_eq (u : EqOn J H (H ⁻¹' M)) : J ⁻¹' M = H ⁻¹' M := by
  have j := u.image_eq
  rw [image_preimage_eq _ H.surjective] at j
  exact (congrArg (fun U => J ⁻¹' U) j.symm).trans (J.injective.preimage_image _)

theorem symm_eq (u : EqOn J H (H ⁻¹' M)) : EqOn J.symm H.symm M :=
  fun x m => J.symm_apply_eq.mpr ((u (show H.symm x ∈ H ⁻¹' M by simpa)).trans
    (H.apply_symm_apply x)).symm

theorem Trim.rechart (q : Trim K H S I O L P a b d e M) (h : PL.Made J)
    (p : EqOn J H S) (u : EqOn J H (reduced H d e M)) :
    Trim K J S I O L P a b d e M := by
  have old := q.old.rechart h p
  have sm := q.small.rechart h u
  have eq : reduced J d e M = reduced H d e M := pre_eq u
  rw [← eq] at sm
  have through := sm.links
  rw [Links,reduced,image_preimage_eq _ J.surjective] at through
  refine ⟨old,⟨old.links,old.sector.side J,?_,?_,?_,?_,q.cut.closed,q.cut.new,?_,?_⟩,sm⟩
  · rw [p.image_eq]; exact q.cut.front
  · rw [p.image_eq]; exact q.cut.back
  · rw [p (Links.first q.old.links)]; exact q.cut.start
  · rw [p (Links.last q.old.links)]; exact q.cut.finish
  · rintro x ⟨m,z,n,e⟩
    have a := symm_eq u (q.cut.new.wall m)
    rw [← e,J.symm_apply_apply] at a
    exact q.cut.rim ⟨m,z,n,(H.eq_symm_apply.mp (a.trans (congrArg H.symm e)))⟩
  apply disjoint_left.mpr
  rintro x m ⟨z,n,e⟩
  have a := symm_eq u (q.cut.new.wall m)
  rw [← e,J.symm_apply_apply] at a
  exact disjoint_left.mp q.cut.free m ⟨z,n,H.eq_symm_apply.mp (a.trans (congrArg H.symm e))⟩

theorem Cell.trim_fixed {A B : Set Sphere} (s : Cell K H S I O a b) (p : ∀ t, BoxAt K t)
    (z : Fence K W) (o : IsOpen U) (m : K.curve '' Icc a b ⊆ U)
    (x : A ∈ 𝓝 (onK K a)) (y : B ∈ 𝓝 (onK K b)) :
    ∃ J L P d e M, Trim K J S I O L P a b d e M ∧ EqOn J H S ∧ EqOn J H W ∧
      pane J d ⊆ A ∧ pane J e ⊆ B ∧ shell d e M ⊆ J '' U := by
  obtain ⟨J,d,e,M,h,eq,ex,t,u,v,w⟩ := s.sector.sleeve_fixed z p o m
    (X := OnePoint.some ⁻¹' A) (Y := OnePoint.some ⁻¹' B)
    (OnePoint.continuous_coe.tendsto _ x) (OnePoint.continuous_coe.tendsto _ y)
  obtain ⟨L,P,q⟩ := placed_cell h t.through s.lt s.short
  refine ⟨J,L,P,d,e,M,⟨s.rechart h eq,t,q⟩,eq,ex,?_,?_,w⟩
  · exact (image_mono u).trans (by rw [place_image]; exact image_preimage_subset _ _)
  exact (image_mono v).trans (by rw [place_image]; exact image_preimage_subset _ _)

theorem Cell.divide_fixed (s : Cell K H S I O a b) (p : ∀ t, BoxAt K t)
    (z : Fence K W) (i : a < l) (j : l < r) (m : r < b) :
    ∃ t ∈ Ioo l r, ∃ J d e f L P R Q, Cell K J S I O a b ∧ EqOn J H S ∧ EqOn J H W ∧
      SectionAt K J S a t b d e f ∧ Cell K J (Piece J f d) L P a t ∧
      Cell K J (Piece J f e) R Q t b ∧ Banks.Cut (pane J d) (pane J e) (pane J f) I O L P R Q := by
  obtain ⟨t,n,J,d,e,f,h,w,ex,k⟩ := dividing_fixed z p s.made s.links i j m s.short
  have a0 := i.trans n.1
  have b0 := n.2.trans m
  obtain ⟨L,P,q⟩ := placed_cell h k.left a0 (b0.trans s.short)
  obtain ⟨R,Q,v⟩ := placed_cell h k.right b0 (by linarith [s.short])
  have z := s.rechart h w
  exact ⟨_,n,_,_,_,_,_,_,_,_,z,w,ex,k,q,v,partition z a0 b0 k q v⟩

end
end Tame.Subdivision

end
