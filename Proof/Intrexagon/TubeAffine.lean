module

public import Intrexagon.TubeInside

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {I O L P : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane} {R : Domain → Sphere}
variable {p : Domain}

theorem Trim.outside (q : Trim K H S I O L P a b d e M) :
    ∃ x, place H x ∉ closure L ∪ closure O := by
  obtain ⟨N,p,_,_⟩ := q.outer
  have t : ∃ x ∈ H '' S, x ∉ panel d ∪ panel e := by
    by_contra! w
    obtain ⟨y,a,b⟩ := isPreconnected_closed_iff.mp p.round.connected (panel d) (panel e)
      p.left.compact.isClosed p.right.compact.isClosed (fun _ h => w _ h)
      ⟨_,q.cut.old.first.sheet,face_sub _ q.cut.start⟩
      ⟨_,q.cut.old.last.sheet,face_sub _ q.cut.finish⟩
    exact disjoint_left.mp p.sep b.1 b.2
  obtain ⟨x,i,j⟩ := t
  have m : place H x ∈ surface S := by rw [← place_image H]; exact mem_image_of_mem _ i
  have n : place H x ∉ closure L := fun h =>
    j ((place_inj H).mem_set_image.mp (show place H x ∈ place H '' (panel d ∪ panel e) by
      rw [image_union]; exact q.meet.subset ⟨h,q.old.split.right.limit m⟩))
  obtain ⟨y,⟨a,b⟩,k⟩ := q.old.split.left.meet m (inter_mem
    ((place_open H).isOpen_range.mem_nhds (mem_range_self x)) (isClosed_closure.isOpen_compl.mem_nhds n))
  obtain ⟨z,rfl⟩ := a
  exact ⟨z,not_or.mpr ⟨b,fun t => q.old.split.swap.opposite.subset t k⟩⟩

structure InSpace (R : Domain → Sphere) (E : Sphere ≃ₜ World) (F : Domain → R3) : Prop where
  agrees : ∀ p ∈ Tube, E (R p) = ↑(F p)
  eastForm : Form flank (F ∘ east)
  westForm : Form flank (F ∘ west)

theorem Trim.affine (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    ∃ E F, InSpace R E F := by
  obtain ⟨x,n⟩ := q.outside
  have k := q.cut.new.round.compact.union q.cut.old.round.compact
  have u : x ∉ shell d e M ∪ H '' S := by
    rintro (m|m)
    · exact n (Or.inl (q.limit m))
    exact n (Or.inr (q.old.split.right.limit (by rw [← place_image H]; exact mem_image_of_mem _ m)))
  obtain ⟨J,g,t,p,w⟩ := Turnover.move k u
  let E := H.onePointCongr.trans J
  have h : E (place H x) = ∞ := by
    change J ↑(H (H.symm x)) = _
    rwa [H.apply_symm_apply]
  have j (y) (m : y ∈ shell d e M ∪ H '' S) : E (place H y) = ↑(g y) := by
    change J ↑(H (H.symm y)) = _
    rw [H.apply_symm_apply,w _ m]
  have v (u) (m : u ∈ Tube) : ∃ y : R3, E (R u) = ↑y := by
    have r : E (R u) ∈ range (OnePoint.some : R3 → World) := by
      rw [← OnePoint.compl_infty,mem_compl_iff,mem_singleton_iff,← h]
      exact fun l => n (E.injective l ▸ c.fit.maps m)
    exact r.imp fun _ l => l.symm
  choose! F a using v
  have b (u) (m : u ∈ skin) (y) (l : R u = place H y) : F u = g y := by
    have z : R u ∈ surface (reduced H d e M) ∪ surface S :=
      ((q.wall c).subset (mem_image_of_mem R m)).1
    rw [l,reduced,placed,← place_image H,← image_union] at z
    apply OnePoint.coe_injective
    rw [← a _ (skin_tube m),l,j _ ((place_inj H).mem_set_image.mp z)]
  obtain ⟨f,b₁,u₁⟩ := c.parts.first.formulas
  obtain ⟨f',b₂,u₂⟩ := c.parts.second.formulas
  exact ⟨E,F,a,((p.comp b₁ (mapsTo_univ _ _)).mono flank_cube).congr
    (fun _ m => (b _ m.2 _ (u₁ (flank_cube m))).symm),
    ((p.comp b₂ (mapsTo_univ _ _)).mono flank_cube).congr
      (fun _ m => (b _ m.2 _ (u₂ (flank_cube m))).symm)⟩

end
end Tame.Subdivision

end
