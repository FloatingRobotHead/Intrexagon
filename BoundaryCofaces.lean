module
public import BoundaryPure
public import TriangleFaces
public import InducedFaces

@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Terminal
noncomputable section

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem boundary_extend (charts : HasBoundaryCharts H.interiorSetᶜ) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (x : H.B.X) {A : Set D.V} (ne : A.Nonempty)
    (hit : A ⊆ {i | x ∈ D.star i}) (sub : A ⊆ W) :
    ∃ s : Overlap D.star 3, A ⊆ (↑s.val : Set D.V) ∧ (↑s.val : Set D.V) ⊆ W := by
  obtain ⟨t,eq⟩ := D.simplex x hit rfl
  obtain ⟨z,hz⟩ := D.overlap_point t (Set.ncard_pos (toFinite A) |>.mpr ne)
  have h := hz.trans eq
  obtain ⟨y,hy,keep,size⟩ := D.boundary_pure charts z
    ((D.mark_bd bd z).mpr (h ▸ sub))
  obtain ⟨s,sy⟩ := D.simplex y Subset.rfl size
  exact ⟨s,fun i hi => sy.symm.subset (keep i (h.symm.subset hi)),
    sy.subset.trans ((D.mark_bd bd y).mp hy)⟩

theorem boundary_cofaces (charts : HasBoundaryCharts H.interiorSetᶜ) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    {k : ℕ} (pos : 0 < k) (t : Overlap (induced D.star W) k) :
    ∃ s : Overlap (induced D.star W) 3, t.val ⊆ s.val := by
  let r := includeFace D.star W t
  obtain ⟨x,hx⟩ := r.property.2
  have ne : (↑r.val : Set D.V).Nonempty := Finset.coe_nonempty.mpr
    (Finset.card_pos.mp (r.property.1.symm ▸ pos))
  obtain ⟨b,inc,part⟩ := D.boundary_extend charts bd x ne (fun i h => hx i h)
    ((include_range D.star W _).mp (mem_range_self t))
  obtain ⟨s,hs⟩ := (include_range D.star W b).mpr part
  exact ⟨s,(include_subset D.star W t s).mp (by rwa [hs])⟩

end Presentation.Rise.Triangulation

theorem Terminal.overlap_full_cover {V X : Type} (U : V → Set X) (S : Skeleton)
    (v : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (ends : ∀ a i, i ∈ (E a).val ↔ i = v (S.left a) ∨ i = v (S.right a))
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (ne : ∀ i, (U i).Nonempty)
    (pure : ∀ {k : ℕ}, 0 < k → ∀ t : Overlap U k, ∃ s : Overlap U 3, t.val ⊆ s.val) :
    (∀ w, ∃ a, w = S.left a ∨ w = S.right a) ∧ (∀ a, ∃ t, a ∈ S.sidesOf t) := by
  classical
  constructor
  · intro w
    obtain ⟨x,hx⟩ := ne (v w)
    let p : Overlap U 1 := ⟨{v w},Finset.card_singleton _,x,
      fun i hi => (Finset.mem_singleton.mp hi).symm ▸ hx⟩
    obtain ⟨s,sub⟩ := pure (by decide) p
    obtain ⟨e,inc,into,card⟩ := Finset.exists_subsuperset_card_eq sub
      (show p.val.card ≤ 2 by rw [p.property.1]; decide) (by rw [s.property.1]; decide)
    obtain ⟨y,hy⟩ := s.property.2
    let edge : Overlap U 2 := ⟨e,card,y,fun j hj => hy j (into hj)⟩
    obtain ⟨a,ha⟩ := E.surjective edge
    have here : v w ∈ (E a).val := by rw [ha]; exact inc (Finset.mem_singleton_self _)
    exact ⟨a,((ends a (v w)).mp here).imp (fun h => v.injective h) (fun h => v.injective h)⟩
  intro a
  obtain ⟨s,sub⟩ := pure (by decide) (E a)
  exact ⟨T.symm s,(sides _ _).mpr (by rwa [T.apply_symm_apply])⟩

end
end WeakSakuma
end
