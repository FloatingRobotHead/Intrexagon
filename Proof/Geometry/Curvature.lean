module

public import Simple
public import Input
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Real EuclideanGeometry Set
noncomputable section

def turningSum {n : ℕ} [NeZero n] (v : Fin n → Space) : ℝ :=
  ∑ i : Fin n, (π - ∠ (v (i-1)) (v i) (v (i+1)))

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

theorem fary_milnor (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ENNReal.ofReal (4*π) < totalCurvature K := by
  obtain ⟨t,o,m,tr⟩ := A K kn
  exact curvature_of_six K t o m _ rfl (Direct.trefoil_angles tr)

end
end Tame

end
