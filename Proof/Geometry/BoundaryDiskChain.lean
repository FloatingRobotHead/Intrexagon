module
public import TerminalEuler
public import SimpleCap
public import SimpleCycle
public import Triangulate
public import InducedVertex
public import Piece

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal Module
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem surface_data (N : Numbered D.star) (cf : Continuous F)
    (out : range H.curve ⊆ H.interiorSetᶜ) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∃ L, N.sk.thin L ∧
      N.sk.ExactOn L (N.sk.usedEdges L ∪ D.asLoop.curveEdges N.sk N.v) := by
  obtain ⟨W,bd⟩ := D.boundary
  obtain ⟨B⟩ := numbered (induced D.star W) (fun i => D.asLoop.star_nonempty i.val)
  obtain ⟨cov,faces⟩ := overlap_full_cover _ B.sk B.v B.E B.T B.ends B.sides
    (fun i => D.asLoop.star_nonempty i.val) (D.boundary_cofaces charts bd)
  have tet := D.vertex_cofaces cf charts
  obtain ⟨i,_⟩ := D.K.star_exists D.e (H.curve 0)
  have : Nonempty (Overlap D.star 4) := ⟨(tet i).choose⟩
  have pair := D.coface_pair cf charts bd
  obtain ⟨ex,two⟩ := N.sharp B pair (D.tetra_connected cf charts)
    (N.nerve.exact_of_equiv N.v D.star_exact) ⟨N.v.symm i⟩ (D.link_exact cf charts) tet cov faces
  let e : Fin B.sk.e ↪ Fin N.sk.e := N.edges B
  let b : Fin B.sk.f ↪ Fin N.sk.f := N.faces B
  let L := Finset.univ.map b
  have sides (t) : N.sk.sidesOf (b t) = (B.sk.sidesOf t).map e :=
    index_sides_eq D.star W N.sk B.sk N.E N.T B.E B.T N.sides B.sides t
  have side (a t) (ha : a ∈ N.sk.sidesOf (b t)) : a ∈ range e := by
    rw [sides] at ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact ⟨i,rfl⟩
  refine ⟨L,?_,?_⟩
  · intro a
    change ((Finset.univ.map b).filter fun t => a ∈ N.sk.sidesOf t).card ≤ 2
    rw [Finset.filter_map,Finset.card_map]
    by_cases ha : a ∈ range e
    · obtain ⟨u,rfl⟩ := ha
      simpa [sides] using (two u).le
    simp [fun t => mt (side a t) ha]
  intro x h
  have hx : N.sk.d₁ x ∘ b = 0 := funext fun t => h _ (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩)
  rw [N.restrict_chain B x] at hx
  obtain ⟨y,hy⟩ := B.sk.allExact_iff.mp ex (LinearMap.mem_ker.mpr hx)
  obtain ⟨z,hz⟩ := induced_vertex D.star W N.sk B.sk N.v B.v N.E B.E N.ends B.ends y
  refine ⟨z,?_⟩
  intro a ha
  suffices a ∈ range e by
    obtain ⟨u,rfl⟩ := this
    exact congrFun (hz.trans hy) u
  rcases Finset.mem_union.mp ha with ht|hc
  · obtain ⟨t,ht,hs⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ht
    exact side a u hs
  obtain ⟨_,⟨s,rfl⟩,hl,hr⟩ := (D.asLoop.mem_curveEdges N.sk N.v a).mp hc
  have inc := (D.mark_bd bd _).mp (out (mem_range_self s))
  apply (index_range D.star W N.E B.E a).mpr
  intro j hj
  rcases (N.ends a j).mp hj with rfl|rfl
  · exact inc hl
  · exact inc hr

end
end WeakSakuma.Presentation.Rise.Triangulation
end
