module

public import Intrexagon.Consequences.Further

public section

open IndependentIntrexagon Set Real
-- Check the actual types against the unbundled hypothesis without importing
-- the original proof, any certificate, or a tame-knot premise.
section
variable (A : ∀ K : Knot, ¬ IsUnknot (range K.curve) → HasTrefoilHexagon K)
  (K : Knot) (h : ¬ IsUnknot (range K.curve))
include A h

example : ENNReal.ofReal (4*π) < totalCurvature K := fary_milnor A K h

example : ∃ x : Space, ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → Hull.FourCuts K H (H x) :=
  second_hull A K h

example : ∃ (H : Space →ₗ[ℝ] ℝ) (s : ℝ), H ≠ 0 ∧
    ∃ x : Fin 6 → Space, (∀ i, x i ∈ range K.curve ∩ {p | H p = s}) ∧
      Function.Injective (fun i => connectedComponentIn (range K.curve ∩ {p | H p = s}) (x i)) :=
  milnor_six A K h

#check second_hull_segment A K h

#check crookedness A K h

#check four_sections A K h

#check open_six A K h

#check superbridge_lower A K h
end
#check IndependentIntrexagon.Direct.arbitrary_hexagon
#check IndependentIntrexagon.shared_geometry
#check IndependentIntrexagon.fary_milnor
#check IndependentIntrexagon.second_hull
#check IndependentIntrexagon.second_hull_contacts
#check IndependentIntrexagon.milnor_six
#print axioms IndependentIntrexagon.Direct.arbitrary_hexagon
#print axioms IndependentIntrexagon.shared_geometry
#print axioms IndependentIntrexagon.fary_milnor
#print axioms IndependentIntrexagon.second_hull
#print axioms IndependentIntrexagon.second_hull_contacts
#print axioms IndependentIntrexagon.milnor_six
#check IndependentIntrexagon.second_hull_segment
#check IndependentIntrexagon.crookedness
#check IndependentIntrexagon.four_sections
#check IndependentIntrexagon.open_six
#check IndependentIntrexagon.superbridge_lower
#print axioms IndependentIntrexagon.second_hull_segment
#print axioms IndependentIntrexagon.crookedness
#print axioms IndependentIntrexagon.four_sections
#print axioms IndependentIntrexagon.open_six
#print axioms IndependentIntrexagon.superbridge_lower
#print axioms IndependentIntrexagon.Direct.obstruction

end
