module
public import EdgeView

@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Function Topology Radial Metric
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

variable {F : Domain → R3} {R : ℝ}

def presentation (eq : A.region = exterior F R) : Presentation F R where
  V := A.V
  K := A.K
  dim := A.dim
  e := A.realize
  emb := A.realize_embedding
  image := A.realize_range.trans eq

theorem chart_region (eq : A.region = exterior F R) (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R)
    {m : R3} (hm : m ∈ A.region) (bd : m ∉ interior A.region) :
    BoundaryChartAt ((Subtype.val : ↥A.region → R3) ⁻¹' (interior A.region)ᶜ) ⟨m,hm⟩ := by
  let e := A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr A.realize_range)
  have same (p : ↥A.region) : p.val ∉ interior A.region ↔
      e.symm p ∈ (A.presentation eq).openPartᶜ := by
    change p.val ∉ interior A.region ↔ (e (e.symm p)).val ∉ inside F R
    rw [e.apply_symm_apply,← interior_exterior cf,← eq]
  exact BoundaryChartAt.pullback (e := e.symm.toOpenPartialHomeomorph)
    (D := (A.presentation eq).openPartᶜ) (mem_univ _) (fun p _ => same p)
    ((A.presentation eq).boundary_charts cf hi ho bound _ ((same ⟨m,hm⟩).mp bd))

end
end WeakSakuma.FiniteCells
end
