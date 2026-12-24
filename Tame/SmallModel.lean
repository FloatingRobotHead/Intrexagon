module

public import Tame.ChangedRay

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split
open Tame.Model Set Metric
noncomputable section

variable (K : Knot) {τ ρ δ ε : ℝ}

theorem vector_bound (z : Base τ) (h : Time) {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) :
    ‖vector (first K z) (travel K (z,h)) (second K z) k‖ ≤ diam (range K.curve) := by
  have bd (x : Space) (hx : x ∈ range K.curve) :
      ‖second K z - x‖ ≤ diam (range K.curve) := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem (knot_compact K).isBounded ⟨_, rfl⟩ hx
  have e : vector (first K z) (travel K (z,h)) (second K z) k =
      (1-k) • (second K z - first K z) + k • (second K z - travel K (z,h)) := by
    unfold vector
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg (sub_nonneg.mpr hk.2), norm_smul_of_nonneg hk.1]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (bd (first K z) ⟨_, rfl⟩) (sub_nonneg.mpr hk.2))
    (mul_le_mul_of_nonneg_left (bd (travel K (z,h)) ⟨_, rfl⟩) hk.1)).trans ?_
  exact le_of_eq (by ring)

theorem station_interval (ht : 0 < τ) (hd : 0 < δ)
    (z : Base τ) (h : Time) {k r : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc 0 (lastStation K)) (g : ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r) :
    station δ (first K z) (travel K (z,h)) (second K z) k r ∈
      Icc (1 + ρ / max δ (diam (range K.curve))) (1 + lastStation K / δ) := by
  have low := counted_ge (secant_isometry K ht z) (secant_mem K z) hr.1 g
  have den : 0 < max δ ‖vector (first K z) (travel K (z,h)) (second K z) k‖ :=
    hd.trans_le (le_max_left _ _)
  unfold station
  constructor
  · exact add_le_add le_rfl (div_le_div₀ hr.1 low den
      (max_le_max le_rfl (vector_bound K z h hk)))
  · exact add_le_add le_rfl (div_le_div₀ (hr.1.trans hr.2) hr.2 hd (le_max_left _ _))

end
end Tame.Ray.Split

end
