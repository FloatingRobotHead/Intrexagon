module

public import Intrexagon.SubdivisionJoin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S D : Set Space} {a b u v t l r : ℝ}
  {I O L R P Q : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {h k i j : Plane → R3} {x y : R3}
attribute [local instance] Double.metric
variable {L' R' P' Q' : Set Sphere}

theorem place_out {D : Set Sphere} :
    place H x ∈ D ↔ x ∈ H '' (OnePoint.some ⁻¹' D) :=
  ⟨fun y => ⟨_,y,H.apply_symm_apply _⟩,by
    rintro ⟨v,h,rfl⟩
    rwa [place_apply]⟩

theorem Trim.contact (p : Trim K H S I O L P a b d e M)
    (m : x ∈ shell d e M) (n : place H x ∈ closure O) :
    x ∈ panel d ∪ panel e := p.cut.meet.subset ⟨m,place_out.mp n⟩

theorem Trim.limit (p : Trim K H S I O L P a b d e M)
    (m : x ∈ shell d e M) : place H x ∈ closure L :=
  p.small.split.left.limit (by rw [reduced,placed]; exact mem_image_of_mem _ m)

theorem mid_inside (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (l : a < t) (r : t < b) : MapsTo (place H) (face f) I := by
  apply image_subset_iff.mp
  refine s.split.fills (c.disk.connected.image _ (place_open H).continuous.continuousOn) ?_
    ⟨onK K t,⟨_,c.middle,place_apply H _⟩,s.arc (show t ∈ Ioo a b from ⟨l,r⟩)⟩
  rw [← place_image H S]
  exact disjoint_image_of_injective (place_inj H) c.free

theorem meet_common (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (p : Trim K H (Piece H f d) L P L' P' a t h i M)
    (v : Trim K H (Piece H f e) R Q R' Q' t b i k N)
    (ha : panel h ⊆ face d) :
    shell h i M ∩ shell i k N ⊆ panel i := by
  rintro x ⟨m,n⟩
  have j := closure_mono v.sub (v.limit n)
  have l := closure_mono q.swap.inner j
  apply (p.contact m l).resolve_left
  intro g
  have a : place H x ∈ pane H d := mem_image_of_mem _ (face_sub _ (ha g))
  have b : place H x ∉ pane H e := mt (place_inj H).mem_set_image.mp
    (disjoint_left.mp c.cap.miss (ha g))
  exact q.right.opposite.subset j (q.outside a b)

theorem old_contact (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (p : Trim K H (Piece H f d) L P L' P' a t h i M)
    (v : Trim K H (Piece H f e) R Q R' Q' t b i k N)
    (mi : panel i ⊆ face f) (m : x ∈ shell h i M ∪ shell i k N)
    (n : place H x ∈ closure O) : x ∈ panel h ∪ panel k := by
  have h : x ∉ panel i := fun u => s.split.swap.opposite.subset n
    (mid_inside s c p.old.lt v.old.lt (mi u))
  exact m.imp (fun j => (p.contact j (closure_mono q.guard n)).resolve_right h)
    (fun j => (v.contact j (closure_mono q.guard' n)).resolve_left h)

end
end Tame.Subdivision

end
