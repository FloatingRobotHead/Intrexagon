module

public import Intrexagon.Consequences.Angles
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace IndependentIntrexagon
open Real EuclideanGeometry Set
noncomputable section
/-- The turning angle is the supplement of the angle between the two rays
from the vertex. Index arithmetic in Fin n closes the polygon. -/
def turningSum {n : ℕ} [NeZero n] (v : Fin n → Space) : ℝ :=
  ∑ i : Fin n, (π - ∠ (v (i-1)) (v i) (v (i+1)))

/-- Milnor's supremum over all cyclic samples of at least three distinct
parameters. The polygon need not be simple. Infinite curvature is allowed. -/
def totalCurvature (K : Knot) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (turningSum (K.curve ∘ t))

lemma curvature_of_six (K : Knot) (t : Fin 6 → ℝ) (ord : StrictMono t)
    (m : ∀ i, t i ∈ Ico 0 1) (v : Fin 6 → Space) (hv : K.curve ∘ t = v)
    (small : interiorSix (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) < 2*π) :
    ENNReal.ofReal (4*π) < totalCurvature K := by
  have bound : ENNReal.ofReal (turningSum v) ≤ totalCurvature K := by
    rw [←hv]
    exact le_iSup_of_le 3 (le_iSup_of_le t (le_iSup_of_le ord (le_iSup_of_le m le_rfl)))
  apply lt_of_lt_of_le _ bound
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  unfold turningSum
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one]
  change π - ∠ (v 5) (v 0) (v 1) + (π - ∠ (v 0) (v 1) (v 2) +
    (π - ∠ (v 1) (v 2) (v 3) + (π - ∠ (v 2) (v 3) (v 4) +
    (π - ∠ (v 3) (v 4) (v 5) + (π - ∠ (v 4) (v 5) (v 0)))))) > 4*π
  unfold interiorSix at small
  linarith
end
end IndependentIntrexagon

end
