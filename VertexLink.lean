module
public import PLRecognize
public import VertexInj

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation) (v : D.V)

abbrev Neighbor := LinkVertex D.star v

def linkMark (x : ↥(D.opposite v)) : Set (D.Neighbor v) :=
  {i | x.val ∈ D.star i.val}

abbrev linkProjection (x : ↥(D.opposite v)) : R3 := P.e (H.r.q x.val)

theorem neighbor_of_mem {x : ↥(D.opposite v)} {i : D.V} (h : x.val ∈ D.star i) :
    i ≠ v ∧ (D.star v ∩ D.star i).Nonempty :=
  ⟨fun e => x.property.2 (e ▸ h), x.property.1.imp fun _ hy => ⟨hy.1,hy.2 i h⟩⟩

theorem link_ne (x : ↥(D.opposite v)) : (D.linkMark v x).Nonempty := by
  obtain ⟨i,hi⟩ := D.K.star_exists D.e x.val
  exact ⟨⟨i,D.neighbor_of_mem v (x := x) hi⟩,hi⟩

theorem link_support (A : Set (D.Neighbor v)) (B : Set D.V)
    (mem : ∀ i : D.Neighbor v, i ∈ A ↔ i.val ∈ B) (x : ↥(D.opposite v)) :
    D.linkMark v x ⊆ A ↔ {i | x.val ∈ D.star i} ⊆ B := by
  constructor
  · intro h i hi
    exact (mem ⟨i,D.neighbor_of_mem v (x := x) hi⟩).mp (h hi)
  exact fun h i hi => (mem i).mpr (h hi)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
