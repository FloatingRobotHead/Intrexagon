module
public import FlatCap
public import BoundaryDiskChain
public import FlatTriangles

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

include D in
theorem flat_boundary (cf : Continuous F)
    (em : IsClosedEmbedding H.curve) (sub : range H.curve ⊆ H.interiorSetᶜ)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∃ g : StandardDisk → H.B.X, IsClosedEmbedding g ∧
      (∀ s, g (diskBoundary s) = H.curve s) ∧
      FlatCover (range ((P.e ∘ H.r.q) ∘ g)) 2 := by
  obtain ⟨N⟩ := numbered D.star D.asLoop.star_nonempty
  obtain ⟨L,thin,fill⟩ := D.surface_data N cf sub charts
  obtain ⟨A,h⟩ := D.asLoop.pl_piece N em thin fill (q := 0) (w := 0) (.inr rfl) (by simp)
  obtain ⟨g,eg,rg,bg⟩ := FlatLoop.prescribe em h
  refine ⟨g,eg,bg,?_⟩
  obtain ⟨v,hv⟩ := D.project_cells
  refine affine_planes v (fun z => D.e.symm (g z)) (fun z => ?_) (fun z => ?_)
  · have h := hv (D.e.symm (g z))
    rw [Homeomorph.apply_symm_apply] at h
    exact h
  have h := mem_range_self (f := g) z
  rw [rg] at h
  obtain ⟨_,t,_,k⟩ := h
  apply le_trans _ (le_of_eq ((ncard_coe_finset _).trans (N.T t).property.1))
  exact ncard_le_ncard fun i hi => k ((D.in_star_iff (g z) i).mpr hi)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
