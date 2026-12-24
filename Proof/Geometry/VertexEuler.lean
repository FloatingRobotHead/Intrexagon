module
public import BoundaryDiskChain
public import VertexDual

@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)
    (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (hv : v ∈ W) (N : Numbered (linkFamily D.star v))
include cf charts bd hv

omit hv in
theorem vertex_pair (t : {s : Overlap D.star 3 // v ∈ s.val}) :
    (Finset.univ.filter fun a => vertex_edges D.star v N t ∈ N.sk.sidesOf a).card =
      if (↑t.val.val : Set D.V) ⊆ W then 1 else 2 := by
  rw [incident_count,D.coface_pair cf charts bd]

private theorem vertex_free : N.sk.free Finset.univ := by
  obtain ⟨x,hx⟩ := D.asLoop.star_nonempty v
  obtain ⟨t,h,sub⟩ := D.boundary_extend charts bd x (singleton_nonempty v)
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hv)
  refine ⟨vertex_edges D.star v N ⟨t,h (mem_singleton _)⟩,?_⟩
  rw [incident_count,D.coface_pair cf charts bd,if_pos sub]

theorem vertex_exact :
    N.sk.free Finset.univ ∧ N.sk.thin Finset.univ ∧
      N.sk.ExactOn Finset.univ (N.sk.usedEdges Finset.univ) := by
  have free := D.vertex_free cf charts v bd hv N
  refine ⟨free,?_,?_⟩
  · intro i
    obtain ⟨t,rfl⟩ := (vertex_edges D.star v N).surjective i
    rw [D.vertex_pair cf charts v bd N t]
    split <;> decide
  have ex := N.nerve.exact_of_equiv N.v (D.link_exact cf charts v)
  intro x hx
  obtain ⟨y,hy⟩ := ex x (fun t => hx t (Finset.mem_univ _))
  exact ⟨y,fun i _ => hy i⟩

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
