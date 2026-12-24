module

public import Intrexagon.ArcCell

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {I O L R P Q : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut

theorem Cell.swap (s : Cell K H S I O a b) : Cell K H S O I b (a+1) := by
  refine ⟨s.made,?_,s.short,by linarith [s.lt],s.split.swap,s.rest,?_⟩
  · unfold Links
    rw [K.periodic a]
    exact Through.symm s.links
  rintro z ⟨m,n⟩
  have p := s.arc (show z-1 ∈ Ioo a b from ⟨by linarith,by linarith⟩)
  rwa [← sub_add_cancel z 1,period]

theorem placed_cell (h : PL.Made H) (s : Through (H '' range K.curve) M
    (H (K.curve a)) (H (K.curve b))) (i : a < b) (j : b < a+1) :
    ∃ I O, Cell K H (H ⁻¹' M) I O a b := by
  apply cell h _ i j
  unfold Links
  rwa [image_preimage_eq _ H.surjective]

theorem placed (H : Space ≃ₜ R3) (M : Set R3) : surface (H ⁻¹' M) = place H '' M := by
  rw [← place_image H,image_preimage_eq _ H.surjective]

abbrev Piece (H : Space ≃ₜ R3) (d e : Plane → R3) := H ⁻¹' (panel d ∪ panel e)
abbrev pane (H : Space ≃ₜ R3) (d : Plane → R3) := place H '' panel d

theorem pane_closed (H : Space ≃ₜ R3) (s : Poly.Disk d) : IsClosed (pane H d) :=
  (s.compact.image (place_open H).continuous).isClosed

theorem piece_eq (H : Space ≃ₜ R3) (d e : Plane → R3) :
    surface (Piece H d e) = pane H e ∪ pane H d := by
  rw [Piece,placed,image_union,union_comm]

abbrev SectionAt (K : Knot) (H : Space ≃ₜ R3) (S : Set Space) (a t b : ℝ)
    (d e f : Plane → R3) :=
  Slice (H '' range K.curve) (H '' S) (H (K.curve a)) (H (K.curve b)) (H (K.curve t)) d e f

theorem partition (s : Cell K H S I O a b) (i : a < t) (j : t < b)
    (k : SectionAt K H S a t b d e f) (q : Cell K H (Piece H f d) L P a t)
    (r : Cell K H (Piece H f e) R Q t b) :
    Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q := by
  have inn : place H '' face f ⊆ I := by
    refine s.split.fills (k.disk.connected.image _ (place_open H).continuous.continuousOn) ?_
      ⟨onK K t,⟨_,k.middle,place_apply H _⟩,s.arc (show t ∈ Ioo a b from ⟨i,j⟩)⟩
    rw [← place_image H S]
    exact disjoint_image_of_injective (place_inj H) k.free
  have sub : pane H f ⊆ closure I := by
    rw [pane,panel,← k.disk.full]
    exact (image_closure_subset_closure_image (place_open H).continuous).trans (closure_mono inn)
  have eq : surface S = pane H d ∪ pane H e := by
    rw [← place_image H S,k.cap.union,image_union]
  have dis : Disjoint O (pane H d ∪ pane H e ∪ pane H f) := by
    rw [← eq]
    exact disjoint_left.mpr fun _ m n => s.split.opposite.subset
      (n.elim (fun w => s.split.left.limit w) (fun w => sub w)) m
  have l := q.split
  have l' := r.split
  rw [piece_eq] at l l'
  obtain ⟨u,m,n⟩ := exists_between s.short
  have o := s.rest (show u ∈ Ioo b (a+1) from ⟨m,n⟩)
  have g := q.rest (show u ∈ Ioo t (a+1) from ⟨j.trans m,n⟩)
  have g' := r.rest (show u ∈ Ioo b (t+1) from ⟨m,by linarith⟩)
  refine ⟨pane_closed H k.cap.a,pane_closed H k.cap.b,pane_closed H k.disk,?_,?_,
    eq ▸ s.split,l,l',l.swap.fills s.split.right.connected
      (dis.mono_right (union_subset_union subset_union_left Subset.rfl)) ⟨_,o,g⟩,
    l'.swap.fills s.split.right.connected
      (dis.mono_right (union_subset_union subset_union_right Subset.rfl)) ⟨_,o,g'⟩,?_,?_⟩
  · rw [pane,pane,pane,← image_inter (place_inj H),← image_inter (place_inj H),
      k.front.symm.boundary,k.cap.boundary]
  · rw [pane,pane,pane,← image_inter (place_inj H),← image_inter (place_inj H),
      k.swap.front.symm.boundary,k.cap.symm.boundary]
  · exact ⟨_,mem_image_of_mem (place H) (face_sub _ k.mark),
      mt (place_inj H).mem_set_image.mp (disjoint_left.mp k.cap.miss k.mark)⟩
  exact ⟨_,mem_image_of_mem (place H) (face_sub _ k.next),
    mt (place_inj H).mem_set_image.mp (disjoint_left.mp k.cap.symm.miss k.next)⟩

end
end Tame.Subdivision

end
