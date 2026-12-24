module
public import LinkLower
public import LinkCount
public import Piece

@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
open scoped Classical
noncomputable section
variable {V X : Type} (U : V → Set X) (v : V)
  (N : Numbered (linkFamily U v))

def vertex_faces : {s : Overlap U 4 // v ∈ s.val} ≃ Fin N.sk.f :=
  (Equiv.ofBijective (Overlap.dropVertex U v (k := 3))
    ⟨Overlap.drop_inj U v,Overlap.drop_surj U v (by decide)⟩).trans
    N.T.symm

def vertex_edges : {s : Overlap U 3 // v ∈ s.val} ≃ Fin N.sk.e :=
  (Equiv.ofBijective (Overlap.dropVertex U v (k := 2))
    ⟨Overlap.drop_inj U v,Overlap.drop_surj U v (by decide)⟩).trans
    N.E.symm

theorem vertex_sides (a : {s : Overlap U 3 // v ∈ s.val})
    (b : {s : Overlap U 4 // v ∈ s.val}) :
    vertex_edges U v N a ∈ N.sk.sidesOf (vertex_faces U v N b) ↔ a.val.val ⊆ b.val.val := by
  rw [N.sides]
  simp only [vertex_edges,vertex_faces,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact Overlap.drop_sub U v

theorem incident_count (t : {s : Overlap U 3 // v ∈ s.val}) :
    (Finset.univ.filter fun a => vertex_edges U v N t ∈ N.sk.sidesOf a).card =
      {s : Overlap U 4 | t.val.val ⊆ s.val}.ncard := by
  have inc (s : Overlap U 4) (hs : t.val.val ⊆ s.val) : v ∈ s.val := hs t.property
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun s hs => vertex_faces U v N ⟨s,inc s hs⟩) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (vertex_sides U v N t _).mpr hs
  · intro s r hs hr e
    exact congrArg Subtype.val ((vertex_faces U v N).injective e)
  intro a ha
  obtain ⟨s,rfl⟩ := (vertex_faces U v N).surjective a
  simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at ha
  exact ⟨s.val,(vertex_sides U v N t s).mp ha,rfl⟩

end
end WeakSakuma.Terminal
end
