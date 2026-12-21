module

public import Intrexagon.MainTheorem

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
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
end
