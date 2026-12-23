module

public import Intrexagon.Consequences.Curvature
public import Intrexagon.Consequences.Sections
public import Intrexagon.Consequences.DirectHull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! The only knot-theoretic premise for the three corollaries is the
existence of an embedded trefoil hexagon in traversal order. -/
namespace IndependentIntrexagon
open Set Real Hull

abbrev IntrexagonTheorem : Prop :=
  ∀ K : Knot, ¬ IsUnknot (range K.curve) → HasTrefoilHexagon K

theorem shared_geometry {K : Knot} (hex : HasTrefoilHexagon K) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧ Direct.Facts (K.curve ∘ t) := by
  obtain ⟨t,o,m,tr⟩ := hex
  exact ⟨t,o,m,Direct.arbitrary_hexagon tr⟩

variable (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
include A kn

theorem fary_milnor : ENNReal.ofReal (4*π) < totalCurvature K := by
  obtain ⟨t,o,m,_,_,small⟩ := shared_geometry (A K kn)
  exact curvature_of_six K t o m _ rfl small

theorem second_hull : (secondHull K).Nonempty := by
  obtain ⟨t,o,m,⟨P,Q,_,w⟩,_⟩ := shared_geometry (A K kn)
  refine ⟨P,fun H ne => transfer o (by linarith [(m 0).1,(m 5).2]) ?_⟩
  exact w H (H P) ne (by simp)

-- At a glancing contact two excursions are allowed to share an endpoint.
theorem second_hull_contacts :
    ∃ P : Space, ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 →
      Excursions (fun t => H (K.curve t) - H P) ∨
      Excursions (fun t => H P - H (K.curve t)) := by
  obtain ⟨P,h⟩ := second_hull A K kn
  exact ⟨P,fun H ne => actual_contacts (h H ne)⟩

theorem milnor_six : SixSections K := by
  obtain ⟨t,o,m,_,alts,_⟩ := shared_geometry (A K kn)
  exact sections_of_alternates K t o m alts

#print axioms shared_geometry
#print axioms fary_milnor
#print axioms second_hull
#print axioms second_hull_contacts
#print axioms milnor_six
end IndependentIntrexagon

end
