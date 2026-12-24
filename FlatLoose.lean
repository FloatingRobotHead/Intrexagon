module
public import FlatCap
public import PLLoose
public import FlatSpan

@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Terminal
noncomputable section

theorem loose_of_marked {γ : T → StandardDisk} {f : StandardDisk → R3} {a : T → R3} {U : Set R3}
    (ef : IsClosedEmbedding f) (em : IsClosedEmbedding γ) (planes : FlatCover (range f) 2)
    (bd : FlatCover (range (f ∘ diskBoundary)) 1) (rimEq : f ∘ γ = a)
    (inside : ∀ z, z ∉ range γ → f z ∈ U) (lines : FiniteHulls (range a) 2) :
    LooseDisk id (range a) U := by
  obtain ⟨D,v,lin⟩ := disk_marked (γ := γ) ef.isEmbedding planes bd (by rw [rimEq]; exact lines)
  obtain ⟨N⟩ := numbered D.star D.star_nonempty
  obtain ⟨A,h⟩ := D.disk_piece N em (.inl ef.injective) lin
  let S := D.mark ⁻¹' N.cells A
  have sub : S \ range γ ⊆ f ⁻¹' U := fun z hz => inside z hz.2
  obtain ⟨g,cg,ig,form,bd,allow⟩ := h.loose sub
  refine ⟨f ∘ g,ef.continuous.comp_continuousOn cg,ef.injective.injOn.comp ig (mapsTo_univ _ _),
    form,?_,allow⟩
  rw [comp_assoc,range_comp,bd,← range_comp,rimEq]

theorem FlatSpan.loose {a : T → R3} {U : Set R3} (H : FlatSpan id a U)
    (lines : FiniteHulls (range a) 2) : LooseDisk id (range a) U := by
  obtain ⟨f,ef,edge,inside,planes⟩ := H
  have rimEq : f ∘ diskBoundary = a := funext edge
  refine loose_of_marked ef (boundary_emb.continuous.isClosedEmbedding boundary_emb.injective)
    planes (by rw [rimEq]; exact lines.flat_cover) rimEq ?_ lines
  intro z hz
  obtain ⟨⟨s,t⟩,rfl⟩ := diskPoint_surjective z
  have pos : 0 < t.val := t.property.1.lt_of_ne fun eq =>
    hz ⟨s,by rw [show t = 0 from Subtype.ext eq.symm]; rfl⟩
  exact inside _ (by rw [diskPoint_norm]; exact sub_lt_self _ pos)

end
end WeakSakuma
end
