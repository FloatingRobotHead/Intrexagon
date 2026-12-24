module

public import MarkerRatioLine

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology Realization
noncomputable section

def Pentagon (P : Fin 5 → Space) : Prop :=
  Nonempty (Marker (P 0) (P 1) (P 2) (P 3) (P 4))

def StrictAt (P : Fin 5 → Space) (M : Space) : Prop :=
  Pentagon P ∧ Submodule.span ℝ {M-P 0,P 2-P 0,P 3-P 0} = ⊤

theorem NarrowAt.strict {P : Fin 5 → Space} {M : Space} {B : ℝ} (h : NarrowAt P M B) : StrictAt P M :=
  ⟨⟨h.1.choose⟩,h.2⟩

theorem StrictAt.open_in_plane {P : Fin 5 → Space} {M : Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (h : StrictAt P M) (off : H M ≠ d) :
    ∀ᶠ Q in 𝓝 P, (∀ i, H (Q i)=d) → StrictAt Q M := by
  obtain ⟨⟨mk⟩,sp⟩ := h
  obtain ⟨B,bound⟩ := mk.exists_bound
  have narrow : NarrowAt P M B := ⟨⟨mk,bound⟩,sp⟩
  exact (narrow.open_in_plane off).mono fun _ ok plane => (ok plane).strict

end
end Tame.Triangle

end
