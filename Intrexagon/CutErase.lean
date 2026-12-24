module

public import Intrexagon.CutExchange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

theorem eq_off (p : EqOn E id Uᶜ) (h : x ∉ closure U) : ∀ᶠ y in 𝓝 x, E y = y := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z t
  exact p (show z ∉ U from fun j => t (subset_closure j))

theorem stays (p : EqOn E id Uᶜ) (m : x ∈ U) : E x ∈ U := by
  by_contra n
  have e : E x = x := E.injective (p n)
  exact n (e.symm ▸ m)

theorem support_image (p : EqOn E id Uᶜ) (m : S ⊆ V) (t : U ⊆ V) : E '' S ⊆ V := by
  rintro _ ⟨y,h,rfl⟩
  by_cases e : y ∈ U
  · exact t (stays p e)
  exact (show E y = y from p e).symm ▸ m h

theorem erasing (p : Cyclic K) (c : IsClosed K) (z : Cross S T)
    (h : First K S T x y u v d e a b) (i : x ∈ face e) (w : Rings (S ∩ T) C)
    (l : seam d ∈ C) (o : IsOpen U) (s : panel d ⊆ U) :
    ∃ B J, Through K B u v ∧ B ⊆ U ∪ T ∧ Cross S B ∧ S ∩ B = S ∩ face a ∧
      Rings (S ∩ B) J ∧ J.ncard < C.ncard ∧
      (∀ y ∈ S ∩ B, SameAt B T y) ∧ SameAt B T u ∧ SameAt B T v := by
  have j : seam a ∈ C := h.seam_eq ▸ l
  have q := restrict_face w inter_subset_right h.other j
  have r : (S ∩ T) ∩ face a = S ∩ face a := by
    rw [inter_assoc,inter_eq_self_of_subset_right ((face_sub _).trans h.other.left)]
  rw [r] at q
  obtain ⟨D,f,m,g⟩ := normal_exists_closure_subset h.fixed.a.compact.isClosed
    (o.inter c.isOpen_compl) (show panel d ⊆ U ∩ Kᶜ from fun _ k => ⟨s k,disjoint_left.mp (h.free_disk i) k⟩)
  obtain ⟨H,k,t,eq,near⟩ := remove_disk h.s.round h.front.toPair h.fixed.left (rings_closed q) f m
  let B := H '' (panel d ∪ panel a)
  have n (x) (a : x ∈ K) : x ∉ closure D := fun u => (g u).2 a
  have b : Through K B u v := (h.retained p i).preserve k (fun x a => eq_off t (n x a))
  have sub : S ∩ B ⊆ S ∩ T := eq.subset.trans
    (fun _ w => ⟨w.1,h.other.left (face_sub _ w.2)⟩)
  have v0 (x) (a : x ∈ S ∩ B) : SameAt B T x :=
    (near x (eq.subset a)).trans (h.other.near (eq.subset a).2).symm
  have v1 (x) (k0 : x ∈ K) (a0 : x ∈ face a) : SameAt B T x :=
    SameAt.trans (fixed_germ t (n x k0) _)
      ((h.front.symm.near a0).trans (h.other.near a0).symm)
  refine ⟨B,_,b,support_image t (union_subset_union s h.other.left)
    ((subset_closure.trans g).trans (inter_subset_left.trans subset_union_left)),
    fun x a => (z x (sub a)).change (SameAt.refl _ _) (v0 _ a).symm,eq,?_,
    rings_smaller w h.other j,v0,v1 _ h.t.first.knot (h.together p i),v1 _ h.t.last.knot h.end_t⟩
  exact eq.symm ▸ q

theorem first_cap (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (w : Rings (S ∩ T) C) (a : (S ∩ T).Nonempty) :
    ∃ d e b g, First K S T x y u v d e b g ∧ seam d ∈ C := by
  obtain ⟨d,e,p,j,m,n⟩ := innermost s.round w inter_subset_left s.last.sheet
    (disjoint_right.mp k s.last.knot) a
  have l := w.sub j
  obtain ⟨b,g,r,f,_,z⟩ := matched_division t.round p.a (l.trans inter_subset_right) t.last.sheet
    (disjoint_right.mp (k.mono_left l) t.last.knot)
  have u : Disjoint (face d) T := disjoint_left.mpr fun _ i v =>
    disjoint_left.mp n i ⟨p.left (face_sub _ i),v⟩
  exact ⟨d,e,b,g,⟨s,t,k,p,r,f,u,m,z⟩,j⟩

end
end Tame.Cut

end
