module
public import VertexLink
public import VertexEuler

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_rim (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W)
    (N : Numbered (linkFamily D.star v)) :
    (D.linkMark v) ⁻¹' N.cells Finset.univ = univ ∧
    (D.linkMark v) ⁻¹' N.border Finset.univ = {x : ↥(D.opposite v) | x.val ∈ H.interiorSetᶜ} := by
  let E := vertex_edges D.star v N
  have rim (t : {s : Overlap D.star 3 // v ∈ s.val}) :
      E t ∈ N.sk.faceBoundary Finset.univ ↔ (↑t.val.val : Set D.V) ⊆ W := by
    simp only [E,Skeleton.faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,
      D.vertex_pair cf charts v bd N t]
    split_ifs with h
    · exact iff_of_true (by decide) h
    exact iff_of_false (by decide) h
  have edge (t : {s : Overlap D.star 3 // v ∈ s.val}) :=
    D.link_support v (↑(N.E (E t)).val) (↑t.val.val) (fun i => by
      rw [show N.E (E t) = Overlap.dropVertex D.star v t by simp [E,vertex_edges]; rfl]
      exact Finset.mem_subtype)
  constructor
  · apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,sub⟩ := x.property.1
    obtain ⟨s,hs⟩ := D.point_coface cf charts y
    let t : {s : Overlap D.star 4 // v ∈ s.val} := ⟨s,hs v hy⟩
    let i := vertex_faces D.star v N t
    refine ⟨D.link_ne v x,i,Finset.mem_univ _,?_⟩
    exact (D.link_support v (↑(N.T i).val) (↑t.val.val) (fun j => by
      rw [show N.T i = Overlap.dropVertex D.star v t by simp [i,vertex_faces]; rfl]
      exact Finset.mem_subtype) x).mpr
      (fun k hk => hs k (sub k hk))
  ext x
  change _ ↔ x.val ∈ H.interiorSetᶜ
  rw [D.mark_bd bd]
  constructor
  · rintro ⟨_,i,hi,sub⟩
    obtain ⟨t,rfl⟩ := E.surjective i
    exact ((edge t x).mp sub).trans ((rim t).mp hi)
  intro hx
  obtain ⟨y,hy,sub⟩ := x.property.1
  obtain ⟨t,inc,part⟩ := D.boundary_extend charts bd y
    (A := insert v {i | x.val ∈ D.star i}) (insert_nonempty _ _)
    (insert_subset hy (fun i h => sub i h)) (insert_subset hv hx)
  let u : {s : Overlap D.star 3 // v ∈ s.val} := ⟨t,inc (mem_insert _ _)⟩
  exact ⟨D.link_ne v x,E u,(rim u).mpr part,(edge u x).mpr
    (fun _ hi => inc (mem_insert_of_mem v hi))⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
