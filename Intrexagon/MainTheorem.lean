module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.AngularGeometry
public import Intrexagon.Topology
public import Intrexagon.TrefoilGeometry

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## WildIntrexagon -/
section

/-! # The wild case and the planar reduction -/
namespace Tame
open Set

def IsWild (K : Knot) : Prop := ¬ IsTame K

def WildClaim : Prop := ∀ K : Knot, IsWild K → HasTrefoilHexagon K

/-- The last homeomorphism of the isotopy takes the curve to a round
circle, which the round-triangle lemma takes to a polygon. -/
theorem IsUnknot.tame {K : Knot} (h : IsUnknot (range K.curve)) : IsTame K :=
  h.homeomorphic.tame

theorem IsWild.nontrivial {K : Knot} (w : IsWild K) : ¬ IsUnknot (range K.curve) :=
  fun h => w h.tame

open Level in
/-- Both box arguments use the same two cuts. -/
theorem cuts_of_ends (h : Level.FinishEnds) : Level.CutCases :=
  TwoCutMoves.cuts (after_ends h).two (Tip.repair_of_planar Tip.separate)

/-- The three inputs of the original reduction. -/
theorem wild_after_ends (topology : View.ChartCriterion) (angle : View.BoxTrace)
    (h : Level.FinishEnds) : WildClaim := by
  intro K wild
  by_contra absent
  have cuts := cuts_of_ends h
  exact wild (topology K absent (View.boxes_of_views angle cuts.line cuts.plane absent))

end Tame
end

/-! ## Intrexagon.WitnessOrder -/
section

/-! # Cyclic numbering in either direction
The two tests defining Certified suffice for all twelve choices. -/
namespace Tame.Minor
noncomputable section

def CyclicTest (v : Fin 6 → Space) : Prop :=
  ∃ k : Fin 6, Test (ordinary (fun i => v (i+k))) ∨
    Test (ordinary (fun i => v (-i+k)))

theorem certified_iff_cyclic (v : Fin 6 → Space) : Certified v ↔ CyclicTest v := by
  constructor
  · rintro (h|h)
    · exact ⟨0, Or.inl (by simpa using h)⟩
    exact ⟨1, Or.inl h⟩
  rintro ⟨k,h⟩
  have a : Certified (fun i => v (i+k)) := by
    rcases h with s|s
    · exact Or.inl s
    have t : Certified (fun i => v (-i+k)) := Or.inl s
    simpa using t.reverse
  simpa using a.rotate (-k)

end
end Tame.Minor
end

/-! ## Intrexagon.UniversalCertificate -/
section

/-! # Strict witnesses on every nontrivial embedded circle

Failure of the strict sign test gives passage boxes. The first seam
of the matching then witnesses an unknot isotopy in the same coordinates.
-/
namespace Tame
open Set

/-- Every point has arbitrarily small two-passage boxes if the sign test
cannot succeed anywhere on the original curve. -/
theorem boxes_of_no_certificate (K : Knot) (no : ¬ Minor.HasCertificate K) :
    ∀ t, View.BoxAt K t :=
  let cuts := cuts_of_ends Level.finish_ends
  View.signed_boxes Angle.signed_box_trace cuts.signed_line cuts.signed_plane no

theorem unknot_of_no_certificate (K : Knot) (no : ¬ Minor.HasCertificate K) :
    IsUnknot (range K.curve) :=
  View.unknot_of_boxes K no (boxes_of_no_certificate K no)

/-- The points are in the original coordinates and in increasing traversal order. -/
theorem universal_certificate (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    Minor.HasCertificate K :=
  Classical.byContradiction fun no => nontrivial (unknot_of_no_certificate K no)

theorem wild_certificate (K : Knot) (wild : IsWild K) : Minor.HasCertificate K :=
  universal_certificate K wild.nontrivial

theorem tame_certificate_complete : Minor.TameClaim :=
  fun K _ => universal_certificate K

/-- Equivalently, a sextuple passes the manuscript's eleven-minor test
in some cyclic numbering in one of the two directions. -/
theorem universal_cyclic_test (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Minor.CyclicTest (K.curve ∘ t) := by
  obtain ⟨t,s,m,c⟩ := universal_certificate K nontrivial
  exact ⟨t,s,m,(Minor.certified_iff_cyclic _).mp c⟩

/-- A statement for an arbitrary continuous period-one lift, with the
six vertices, six closed edges and final ambient isotopy spelled out. -/
theorem universal_intrexagon_six (γ : ℝ → Space) (per : Function.Periodic γ 1)
    (continuous : Continuous γ) (embedded : Set.InjOn γ (Ico 0 1))
    (ne : ¬ AmbientIsotopic (range γ) roundCircle) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (γ ∘ t) ∧ Function.Injective (polygonMap (γ ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic
        (⋃ i, edge (γ (t i)) (γ (t (i + 1))) '' Icc 0 1) (torusTrefoil m) :=
  (universal_certificate ⟨γ,per,continuous,embedded⟩ ne).inscribed.unpack

end Tame
end

/-! ## FinishPlane -/
section

/-! # Specialization of the common proof to tame knots -/
namespace Tame

/-- This is the original proposition in Tame.Statement. -/
theorem tame_intrexagon_complete : MainClaim :=
  fun K tame ne => (tame_certificate_complete K tame ne).inscribed

end Tame
end

/-! ## Intrexagon.Universal -/
section

/-! # Inscribed trefoil hexagons for continuous knots
The parameter circle is represented by a period-one lift. No
smoothness, rectifiability or tameness of that lift is assumed. -/
namespace Tame
open Set

/-- Every wild embedded circle admits an inscribed trefoil hexagon. -/
theorem wild_intrexagon (K : Knot) (wild : IsWild K) : HasTrefoilHexagon K :=
  (wild_certificate K wild).inscribed

/-- Every nontrivial embedded circle admits an inscribed trefoil hexagon. -/
theorem universal_intrexagon (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K :=
  (universal_certificate K nontrivial).inscribed

/-- The six parameters can be taken from every sufficiently fine dyadic grid. -/
theorem universal_dyadic (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    ∀ᶠ k : ℕ in Filter.atTop, GridWitness K (2^k) :=
  (universal_intrexagon K nontrivial).dyadic

/-- The expanded geometric conclusion, using the original definitions. -/
theorem inscribed_trefoil (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic (range (polygonMap (K.curve ∘ t))) (torusTrefoil m) :=
  universal_intrexagon K nontrivial

end Tame
end

end
