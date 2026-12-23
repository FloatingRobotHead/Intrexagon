module

public import Intrexagon.Consequences.Bridge

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The Intrexagon theorem for all knots

Every nontrivial continuous embedding of a circle into Euclidean three-space
contains six points in cyclic order whose consecutive straight chords form an
embedded trefoil. No tameness, smoothness or rectifiability is assumed, so the
statement includes wild knots. Either handedness is allowed; both are not claimed.

The period-one lift represents the parameter circle. The half-open edge domains
assign a vertex only to its outgoing edge. Ambient isotopy starts at the identity
and has jointly continuous forward and inverse maps. The definitions below are
explicit, and this statement imports only Mathlib. See MATHEMATICS.md for the
literature comparison and production account.
-/

namespace PalomarIntrexagon
open Set
noncomputable section
/-- Euclidean three-space with its standard inner product and topology. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
/-- Closed unit interval, used for the ambient-isotopy parameter. -/
abbrev Time := Icc (0 : ℝ) 1
/-- Half-open unit interval, assigning a polygon vertex to its outgoing edge. -/
abbrev EdgeTime := Ico (0 : ℝ) 1

/-- A continuous embedding of the parameter circle written using its period-one lift. -/
structure Knot where
  curve : ℝ → Space
  periodic : Function.Periodic curve 1
  continuous : Continuous curve
  embedded : Set.InjOn curve (Ico 0 1)

/-- An ambient isotopy beginning at the identity, with jointly continuous forward and inverse maps, taking S onto T at time one. -/
def AmbientIsotopic (S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H ⟨0, by constructor <;> norm_num⟩ x = x) ∧
    (H ⟨1, by constructor <;> norm_num⟩) '' S = T

/-- The standard unit circle in the xy-plane. -/
def roundCircle : Set Space :=
  range (fun t : ℝ => !₂[Real.cos t, Real.sin t, (0:ℝ)])

/-- The standard (2,3) torus trefoil; the Boolean selects either handedness. -/
def torusTrefoil (mirror : Bool) : Set Space :=
  range (fun t : ℝ => !₂[(2+Real.cos (3*t))*Real.cos (2*t),
    (2+Real.cos (3*t))*Real.sin (2*t),
    if mirror then -(Real.sin (3*t)) else Real.sin (3*t)])

/-- Ambient isotopy to the standard round circle. -/
def IsUnknot (S : Set Space) : Prop := AmbientIsotopic S roundCircle

/-- Affine interpolation from p to q; the straight chord for parameter in [0,1]. -/
def edge (p q : Space) (s : ℝ) := (1-s) • p + s • q

/-- Half-open edges assign every vertex to a unique outgoing edge. -/
def polygonMap {n : ℕ} [NeZero n] (v : Fin n → Space) (a : Fin n × EdgeTime) : Space :=
  edge (v a.1) (v (a.1+1)) a.2

def TrefoilHexagon (v : Fin 6 → Space) : Prop :=
  Function.Injective (polygonMap v) ∧
    ∃ m : Bool, AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)

/-- Six cyclically ordered points of the original embedding form an embedded polygon ambient isotopic to a trefoil of either handedness. -/
def HasTrefoilHexagon (K : Knot) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
    Function.Injective (polygonMap (K.curve ∘ t)) ∧
    ∃ m : Bool, AmbientIsotopic (range (polygonMap (K.curve ∘ t))) (torusTrefoil m)

/-- Every nontrivial embedded circle, including every wild knot, has an inscribed trefoil hexagon on the original embedding. -/
theorem universal_intrexagon (K : Knot) (nontrivial : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K := by
  exact Tame.universal_intrexagon ⟨K.curve, K.periodic, K.continuous, K.embedded⟩ nontrivial

end
end PalomarIntrexagon

namespace PalomarIntrexagon
private def independent (K : Knot) : IndependentIntrexagon.Knot :=
  ⟨K.curve, K.periodic, K.continuous, K.embedded⟩
end PalomarIntrexagon

namespace PalomarIntrexagon.Curvature
open Set EuclideanGeometry
noncomputable section
/-- Sum of exterior turning angles; indices close the polygon. -/
def turningSum {n : ℕ} [NeZero n] (v : Fin n → Space) : ℝ :=
  ∑ i : Fin n, (Real.pi - ∠ (v (i-1)) (v i) (v (i+1)))

/-- Supremum over all cyclic samples of at least three points, allowing infinity. -/
def totalCurvature (K : Knot) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (turningSum (K.curve ∘ t))
end
end PalomarIntrexagon.Curvature

namespace PalomarIntrexagon.Hull
open Set
/-- Alternating weak/strict samples; glancing contacts can count twice. -/
def Wave (a b c d : ℝ) : Prop :=
  (0 < a ∧ b ≤ 0 ∧ 0 < c ∧ d ≤ 0) ∨
  (0 ≤ a ∧ b < 0 ∧ 0 ≤ c ∧ d < 0) ∨
  (a < 0 ∧ 0 ≤ b ∧ c < 0 ∧ 0 ≤ d) ∨
  (a ≤ 0 ∧ 0 < b ∧ c ≤ 0 ∧ 0 < d)

def FourCuts (K : Knot) (H : Space →ₗ[ℝ] ℝ) (s : ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a+1 ∧
    Wave (H (K.curve a)-s) (H (K.curve b)-s) (H (K.curve c)-s) (H (K.curve d)-s)

def secondHull (K : Knot) : Set Space :=
  {x | ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → FourCuts K H (H x)}
end PalomarIntrexagon.Hull

namespace PalomarIntrexagon.ClassicalKnots
open Set
noncomputable section
abbrev Form := Space →ₗ[ℝ] ℝ

/-- Six points in distinct connected components of a plane section. -/
def SixAt (K : Knot) (H : Form) (s : ℝ) : Prop := H ≠ 0 ∧
  ∃ x : Fin 6 → Space, (∀ i, x i ∈ range K.curve ∩ {p | H p = s}) ∧
    Function.Injective (fun i => connectedComponentIn (range K.curve ∩ {p | H p = s}) (x i))

def SixSections (K : Knot) : Prop := ∃ H s, SixAt K H s

def Zigzag (v : Fin 6 → Space) (H : Form) (s : ℝ) : Prop :=
  s < H (v 0) ∧ H (v 1) < s ∧ s < H (v 2) ∧ H (v 3) < s ∧ s < H (v 4) ∧ H (v 5) < s

/-- Non-strict local maxima, counted as points of the knot. -/
def peakSet (K : Knot) (H : Form) : Set Space :=
  K.curve '' {x | IsLocalMax (H ∘ K.curve) x}

def peaks (K : Knot) (H : Form) : ENat := (peakSet K H).encard

/-- Flat maxima are counted by their connected components. -/
def peakComponents (K : Knot) (H : Form) : ENat :=
  (connectedComponentIn (peakSet K H) '' peakSet K H).encard

/-- The stated component-count extension over continuous isotopic representatives. -/
def superbridgeIndex (K : Knot) : ENat :=
  ⨅ (J : Knot) (_ : AmbientIsotopic (range K.curve) (range J.curve)),
    ⨆ (H : Form) (_ : H ≠ 0), peakComponents J H
end
end PalomarIntrexagon.ClassicalKnots

namespace PalomarIntrexagon.Curvature
open Set
/-- Strict Fáry–Milnor bound, allowing infinite total curvature. -/
theorem fary_milnor (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ENNReal.ofReal (4*Real.pi) < totalCurvature K := by
  exact IndependentIntrexagon.fary_milnor IndependentIntrexagon.all_knots (independent K) kn
end PalomarIntrexagon.Curvature

namespace PalomarIntrexagon.ClassicalKnots
open Set
/-- The defined second hull is nonempty for every nontrivial continuous knot. -/
theorem second_hull (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    (Hull.secondHull K).Nonempty := by
  exact IndependentIntrexagon.second_hull IndependentIntrexagon.all_knots (independent K) kn
end PalomarIntrexagon.ClassicalKnots

namespace PalomarIntrexagon.ClassicalKnots
open Set
/-- A plane section has at least six connected components. -/
theorem milnor_six_intersections (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    SixSections K := by
  exact IndependentIntrexagon.milnor_six IndependentIntrexagon.all_knots (independent K) kn
end PalomarIntrexagon.ClassicalKnots

namespace PalomarIntrexagon.ClassicalKnots
open Set
/-- The second hull contains a nondegenerate closed segment. -/
theorem second_hull_segment (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ segment ℝ P Q ⊆ Hull.secondHull K := by
  exact IndependentIntrexagon.second_hull_segment IndependentIntrexagon.all_knots (independent K) kn
end PalomarIntrexagon.ClassicalKnots

namespace PalomarIntrexagon.ClassicalKnots
open Set
/-- Every nonzero linear height has at least two local-maximum points. -/
theorem crookedness (K : Knot) (kn : ¬ IsUnknot (range K.curve)) (H : Form) (ne : H ≠ 0) :
    2 ≤ peaks K H := by
  exact IndependentIntrexagon.crookedness IndependentIntrexagon.all_knots (independent K) kn H ne
end PalomarIntrexagon.ClassicalKnots

namespace PalomarIntrexagon.ClassicalKnots
open Set
/-- For each plane direction, some parallel plane contains four distinct knot points. -/
theorem four_sections (K : Knot) (kn : ¬ IsUnknot (range K.curve)) (H : Form) (ne : H ≠ 0) :
    ∃ s : ℝ, 4 ≤ (range K.curve ∩ {p | H p = s}).encard := by
  exact IndependentIntrexagon.four_sections IndependentIntrexagon.all_knots (independent K) kn H ne
end PalomarIntrexagon.ClassicalKnots

namespace PalomarIntrexagon.ClassicalKnots
open Set
/-- An open family of six-component sections and three-peak directions. -/
theorem open_six (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ U : Set ((Space →L[ℝ] ℝ) × ℝ), IsOpen U ∧ U.Nonempty ∧
      ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ t) ∧ ∀ p ∈ U,
        Zigzag (K.curve ∘ t) p.1.toLinearMap p.2 ∧ SixAt K p.1.toLinearMap p.2 ∧
        3 ≤ peakComponents K p.1.toLinearMap := by
  exact IndependentIntrexagon.open_six IndependentIntrexagon.all_knots (independent K) kn
end PalomarIntrexagon.ClassicalKnots

namespace PalomarIntrexagon.ClassicalKnots
open Set
/-- The defined component-count superbridge index is at least three. -/
theorem superbridge_lower (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    3 ≤ superbridgeIndex K := by
  apply le_iInf; intro J
  apply le_iInf; intro iso
  exact (IndependentIntrexagon.superbridge_lower IndependentIntrexagon.all_knots
    (independent K) kn).trans
      (iInf_le_of_le (independent J) (iInf_le_of_le iso le_rfl))
end PalomarIntrexagon.ClassicalKnots

end
