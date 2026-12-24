module
public import FaceChain
public import FaceBoundary
public import SimpleCycle
public import Triangulate

@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

def LocalTrivial (X : Type) [TopologicalSpace X] : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (p : Y → X), IsCoveringMap p → Surjective p →
    ∃ s : X → Y, Continuous s ∧ ∀ x, p (s x) = x

namespace LocalTrivial
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

theorem homeomorph (h : LocalTrivial X) (e : X ≃ₜ Z) : LocalTrivial Z := by
  intro Y _ p cov onto
  obtain ⟨s,cs,sec⟩ := h _ (cov.homeomorph_comp e.symm) (e.symm.surjective.comp onto)
  refine ⟨s ∘ e.symm,cs.comp e.symm.continuous,fun z => e.symm.injective ?_⟩
  exact sec _

theorem contractible [ContractibleSpace X] : LocalTrivial X := by
  intro Y _ p cov onto
  exact Tower.contractible_lift cov onto id continuous_id

end LocalTrivial
end
end WeakSakuma
end
