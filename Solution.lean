module

public import Poster

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The Intrexagon theorem and sixteen corollaries

The statements below use explicit definitions and import only Mathlib.
Knots are continuous embedded circles, represented by period-one lifts.
No regularity or tameness hypothesis is imposed. The trefoil may have either handedness.
Plane contacts and local-maximum counting are specified below; see MATHEMATICS.md.
-/

namespace PalomarIntrexagon
open Set EuclideanGeometry
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Time := Icc (0 : ℝ) 1
abbrev EdgeTime := Ico (0 : ℝ) 1

structure Knot where
  curve : ℝ → Space
  periodic : Function.Periodic curve 1
  continuous : Continuous curve
  embedded : Set.InjOn curve (Ico 0 1)

def AmbientIsotopic (S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H ⟨0, by constructor <;> norm_num⟩ x = x) ∧
    (H ⟨1, by constructor <;> norm_num⟩) '' S = T

def roundCircle : Set Space :=
  range (fun t : ℝ => !₂[Real.cos t, Real.sin t, (0:ℝ)])

def torusTrefoil (mirror : Bool) : Set Space :=
  range (fun t : ℝ => !₂[(2+Real.cos (3*t))*Real.cos (2*t),
    (2+Real.cos (3*t))*Real.sin (2*t),
    if mirror then -(Real.sin (3*t)) else Real.sin (3*t)])

def IsUnknot (S : Set Space) : Prop := AmbientIsotopic S roundCircle

def edge (p q : Space) (s : ℝ) := (1-s) • p + s • q

def polygonMap {n : ℕ} [NeZero n] (v : Fin n → Space) (a : Fin n × EdgeTime) : Space :=
  edge (v a.1) (v (a.1+1)) a.2

def TrefoilHexagon (v : Fin 6 → Space) : Prop :=
  Function.Injective (polygonMap v) ∧
  ∃ m : Bool, AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)

def HasTrefoilHexagon (K : Knot) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧ TrefoilHexagon (K.curve ∘ t)

abbrev Form := Space →ₗ[ℝ] ℝ
abbrev V6 := Fin 6 → Space

def turningSum {n : ℕ} [NeZero n] (v : Fin n → Space) : ℝ :=
  ∑ i : Fin n, (Real.pi - ∠ (v (i-1)) (v i) (v (i+1)))

def totalCurvature (K : Knot) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (turningSum (K.curve ∘ t))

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

def SixAt (K : Knot) (H : Form) (s : ℝ) : Prop := H ≠ 0 ∧
    ∃ x : Fin 6 → Space, (∀ i, x i ∈ range K.curve ∩ {p | H p = s}) ∧
      Function.Injective (fun i => connectedComponentIn (range K.curve ∩ {p | H p = s}) (x i))

def SixSections (K : Knot) : Prop := ∃ H s, SixAt K H s

def peakSet (K : Knot) (H : Form) : Set Space :=
  K.curve '' {x | IsLocalMax (H ∘ K.curve) x}

def peaks (K : Knot) (H : Form) : ENat := (peakSet K H).encard

def peakComponents (K : Knot) (H : Form) : ENat :=
  (connectedComponentIn (peakSet K H) '' peakSet K H).encard

def superbridgeIndex (K : Knot) : ENat :=
  ⨅ (J : Knot) (_ : AmbientIsotopic (range K.curve) (range J.curve)),
    ⨆ (H : Form) (_ : H ≠ 0), peakComponents J H

def Zigzag (v : Fin 6 → Space) (H : Form) (s : ℝ) : Prop :=
  s < H (v 0) ∧ H (v 1) < s ∧ s < H (v 2) ∧ H (v 3) < s ∧ s < H (v 4) ∧ H (v 5) < s

def visualAngle (K : Knot) (y : Space) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (∑ i : Fin (n+3), ∠ (K.curve (t i)) y (K.curve (t (i+1))))

/-- A collapsed projected edge uses the next edge's direction. -/
def outgoing (v : V6) (i : Fin 6) :=
  if v (i+1) - v i = 0 then v ((i+1)+1) - v (i+1) else v (i+1) - v i

private def sourceKnot (K : Knot) : Tame.Knot :=
  ⟨K.curve, K.periodic, K.continuous, K.embedded⟩

/-- Every nontrivial continuous knot contains an inscribed trefoil hexagon. -/
theorem universal_intrexagon (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K := by
  exact Tame.universal_intrexagon (sourceKnot K) kn

/-- Total curvature is strictly greater than 4π, allowing infinite curvature. -/
theorem fary_milnor (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ENNReal.ofReal (4*Real.pi) < totalCurvature K := by
  exact Tame.fary_milnor Tame.universal_intrexagon (sourceKnot K) kn

/-- The second hull, with the explicit alternating-contact convention, is nonempty. -/
theorem second_hull (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    (secondHull K).Nonempty := by
  exact Tame.second_hull Tame.universal_intrexagon (sourceKnot K) kn

/-- A plane section has at least six connected components. -/
theorem milnor_six (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    SixSections K := by
  exact Tame.milnor_six Tame.universal_intrexagon (sourceKnot K) kn

/-- The second hull contains a nondegenerate closed segment. -/
theorem second_hull_segment (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ segment ℝ P Q ⊆ secondHull K := by
  exact Tame.second_hull_segment Tame.universal_intrexagon (sourceKnot K) kn

/-- Every nonzero height has at least two local-maximum points; plateau points count separately. -/
theorem crookedness (K : Knot) (kn : ¬ IsUnknot (range K.curve)) (H : Form) (ne : H ≠ 0) :
    2 ≤ peaks K H := by
  exact Tame.crookedness Tame.universal_intrexagon (sourceKnot K) kn H ne

/-- Every nonzero normal admits a four-point section avoiding any prescribed finite set of levels. -/
theorem four_sections (K : Knot) (kn : ¬ IsUnknot (range K.curve))
    (H : Form) (ne : H ≠ 0) (B : Set ℝ) (fin : B.Finite) :
    ∃ s : ℝ, s ∉ B ∧ 4 ≤ (range K.curve ∩ {p | H p = s}).encard := by
  exact Tame.four_avoiding Tame.universal_intrexagon (sourceKnot K) kn H ne B fin

/-- An open family of plane equations with six section components and at least three maximum components. -/
theorem open_six (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ U : Set ((Space →L[ℝ] ℝ) × ℝ), IsOpen U ∧ U.Nonempty ∧
      ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ t) ∧ ∀ p ∈ U,
        Zigzag (K.curve ∘ t) p.1.toLinearMap p.2 ∧ SixAt K p.1.toLinearMap p.2 ∧
        3 ≤ peakComponents K p.1.toLinearMap := by
  exact Tame.open_six Tame.universal_intrexagon (sourceKnot K) kn

/-- The component-count superbridge index over continuous isotopic representatives is at least three. -/
theorem superbridge_lower (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    3 ≤ superbridgeIndex K := by
  apply le_iInf; intro J
  apply le_iInf; intro iso
  exact (Tame.superbridge_lower Tame.universal_intrexagon (sourceKnot K) kn).trans
    (iInf_le_of_le (sourceKnot J) (iInf_le_of_le iso le_rfl))

/-- The defined second hull has nonempty interior. -/
theorem solid_second_hull (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    (interior (secondHull K)).Nonempty := by
  exact Tame.Solid.solid_second_hull Tame.universal_intrexagon (sourceKnot K) kn

/-- An open ball off the knot has visual angle greater than 4π. -/
theorem visual_angle (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (x : Space) (r : ℝ), 0 < r ∧ ∀ y ∈ Metric.ball x r,
      y ∉ range K.curve ∧ ENNReal.ofReal (4*Real.pi) < visualAngle K y := by
  exact Tame.Solid.visual_angle Tame.universal_intrexagon (sourceKnot K) kn

/-- If the knot image equals a finite union of closed straight segments, at least six segments are required. -/
theorem six_sticks (K : Knot) (kn : ¬ IsUnknot (range K.curve)) {n : ℕ} (p q : Fin n → Space)
    (cov : range K.curve = ⋃ i, segment ℝ (p i) (q i)) : 6 ≤ n := by
  exact Tame.six_sticks Tame.universal_intrexagon (sourceKnot K) kn p q cov

/-- If the knot image equals a finite union of axis-parallel closed segments, at least twelve segments are required; coordinates may be real. -/
theorem cubic_sticks (K : Knot) (kn : ¬ IsUnknot (range K.curve)) {n : ℕ} (p q : Fin n → Space)
    (cov : range K.curve = ⋃ i, segment ℝ (p i) (q i))
    (axes : ∀ j i k, p j i ≠ q j i → p j k ≠ q j k → i = k) : 12 ≤ n := by
  exact Tame.cubic_sticks Tame.universal_intrexagon (sourceKnot K) kn p q cov axes

/-- One six-point sample has at least 4π turning under every stated linear plane projection. -/
theorem fary_projection (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      ∀ (H : Form) (u : Space), H u = 1 →
        let P := (LinearMap.id : Space →ₗ[ℝ] Space) - H.smulRight u
        let d := outgoing (P ∘ K.curve ∘ t)
        (∀ i, d i ≠ 0) ∧ 4*Real.pi ≤ ∑ i, InnerProductGeometry.angle (d (i-1)) (d i) := by
  exact Tame.fary_projection Tame.universal_intrexagon (sourceKnot K) kn

/-- A continuous straight-edge motion from the chosen hexagon to its one-step cyclic shift or its reversal fixing the first vertex must lose embeddedness. -/
theorem forced_collision (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ t) ∧ ∀ f : Time → V6, Continuous f →
        f 0 = K.curve ∘ t →
        (f 1 = (fun i => K.curve (t (i+1))) ∨ f 1 = (fun i => K.curve (t (-i)))) →
          ∃ s, ¬ Function.Injective (polygonMap (f s)) := by
  exact Tame.forced_collision Tame.universal_intrexagon (sourceKnot K) kn

/-- A common-denominator polynomial representation covering the knot except possibly one point has degree bound at least six. -/
theorem rational_degree (K : Knot) (kn : ¬ IsUnknot (range K.curve)) {ι : Type} (f : ι → Space) (z : ι → ℂ) (q : Space)
    (cover : range K.curve ⊆ insert q (range f))
    (n : ℕ) (D : Polynomial ℂ) (deg : D.natDegree ≤ n) (nz : ∀ t, D.eval (z t) ≠ 0)
    (N : Fin 3 → Polynomial ℂ) (bd : ∀ j, (N j).natDegree ≤ n)
    (coords : ∀ t j, (N j).eval (z t) = D.eval (z t) * f t j) : 6 ≤ n := by
  exact Tame.rational_degree Tame.universal_intrexagon (sourceKnot K) kn f z q cover n D deg nz N bd coords

/-- A finite trigonometric representation covering the knot has highest frequency at least three. -/
theorem harmonic_degree (K : Knot) (kn : ¬ IsUnknot (range K.curve)) (d : ℕ) (a b : ℕ → Space)
    (cover : range K.curve ⊆ range (fun t : ℝ => ∑ j ∈ Finset.range (d+1),
      (Real.cos ((j:ℕ)*t) • a j + Real.sin ((j:ℕ)*t) • b j))) : 3 ≤ d := by
  exact Tame.harmonic_degree Tame.universal_intrexagon (sourceKnot K) kn d a b cover

end
end PalomarIntrexagon
end
