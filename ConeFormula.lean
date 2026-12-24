module

public import ConeTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem distAt_ne (i : Bool) {z : TestPoint D.τ} (h : z ∈ D.S) : D.distAt i z ≠ 0 := by
  obtain ⟨_,_,_,hr,hs,_⟩ := h
  have hv : 0 ≤ D.value i z := by cases i; exact hr.1; exact hs.1
  exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg hv (le_max_of_le_left D.hc.le))).ne'

theorem mix_hits (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (F : Field)
    (P : Fin 6 → Space) (z : TestPoint D.τ) {e : ℝ} (he : e ≠ 0)
    (red : Lift.frameMap (P 0) (P 1) (P 3) (P 4) D.p (Lift.toSpace (D.sample false z)) -
      e • F false (vertices K D.w z.1,D.value false z) = P 2)
    (blue : Lift.frameMap (P 0) (P 1) (P 3) (P 4) D.p (Lift.toSpace (D.sample true z)) -
      e • F true (vertices K D.w z.1,D.value true z) = P 5) :
    Displacement.mix (D.cols z) (fun k => (H (P (modelToCyclic k)) - d) / e) =
      D.target H F z := by
  have defect {s t y : Space} {b : ℝ} (eq : s - e • y = t) :
      (H s - H t) / (b * e) = H y / b := by
    rw [← eq,map_sub,map_smul,smul_eq_mul,sub_sub_cancel,mul_comm e]
    exact mul_div_mul_right _ _ he
  exact (signedCols_mix P H d D.p (D.distAt false z) (D.distAt true z) e
    (D.sample false z) (D.sample true z)).trans (Prod.ext (defect red) (defect blue))

theorem shifted_mix (F : Field) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) {z₀ : TestPoint D.τ}
    (r : D.Real z₀) (s : D.strict z₀) :
    ∀ᶠ z in 𝓝 z₀, ∀ ε : ℝ, 0 < ε → z ∈ D.shifted F ε →
      Displacement.mix (D.cols z) (fun k => (H (K.curve (D.time z k)) - d) / ε) =
        D.target H F z := by
  filter_upwards [StrictAt.eventually_pair s D.ht D.hc D.he D.ce r] with z eq
  rintro ε he ⟨_,_,_,_,_,red,blue,_⟩
  rw [moved, eq.1] at red
  rw [moved, eq.2] at blue
  exact D.mix_hits H d F (fun i => K.curve (timesOf D.hw D.hs z i)) z he.ne' red blue

end
end Tame.Ray.Box.ConeTest

end
