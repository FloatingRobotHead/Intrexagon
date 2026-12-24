module
public import FlatLoop

@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Tower
noncomputable section
variable {γ : T → StandardDisk}

theorem flat_loop_of_hulls {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {k : ℕ}
    (e : StandardDisk ≃ₜ ↥M)
    (hull : FiniteHulls M k) (h : FiniteHulls (range fun s => (e (γ s)).val) 2) :
    Nonempty (FlatLoop γ) := by
  have compact : IsCompact M := isCompact_iff_compactSpace.mpr e.compactSpace
  obtain ⟨I,_,B,r,_⟩ := hull_cells compact hull
    (fun i : Empty => Empty.elim i)
  obtain ⟨J,inst,A,reg,mark,_⟩ := B.mark_hulls h
  let f := Subtype.val ∘ e
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have range_f : range f = M := by
    rw [show f = Subtype.val ∘ e from rfl,range_comp,e.surjective.range_eq,image_univ,Subtype.range_val]
  have line : range (fun s => (e (γ s)).val) = f '' range γ := range_comp f γ
  rw [line] at h mark
  obtain ⟨d,_,curve,dim⟩ := A.marked_curve emb ((reg.trans r).trans range_f.symm) h mark
  exact ⟨⟨A.V,A.K,d,A.vertex_used,curve,dim⟩⟩

end
end WeakSakuma
end
