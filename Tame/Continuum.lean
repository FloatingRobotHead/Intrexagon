module

public import Tame.ThinFrames
public import Tame.BoxGaps
public import Tame.AvoidLevels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set
open scoped RealInnerProductSpace
noncomputable section

def lineCode (A : Set Space) : Space → ℝ := fun x => Metric.infDist x A

theorem lineCode_injective {A B : Set Space}
    (ca : IsClosed A) (na : A.Nonempty) (cb : IsClosed B) (nb : B.Nonempty)
    (eq : lineCode A = lineCode B) : A = B := by
  ext x
  rw [ca.mem_iff_infDist_zero na,cb.mem_iff_infDist_zero nb,
    show Metric.infDist x A = Metric.infDist x B from congrFun eq x]

theorem lineCode_eval_continuous {X : Type*} [TopologicalSpace X] {a v y : X → Space}
    (ca : Continuous a) (cv : Continuous v) (nz : ∀ x, v x ≠ 0) (cy : Continuous y) :
    Continuous (fun x => lineCode (axisLine (a x) (v x)) (y x)) := by
  let n (x : X) := ‖v x‖⁻¹ • v x
  have cn : Continuous n :=
    (cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cv
  have norm (x : X) : ‖n x‖ = 1 := by
    unfold n
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz x))]
  have same (x : X) : axisLine (a x) (n x) = axisLine (a x) (v x) := by
    unfold n axisLine
    rw [Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr (nz x))).isUnit]
  have h := continuous_axis_dist ca cn norm cy
  simp_rw [same] at h
  exact h

theorem lineCode_continuous {X : Type*} [TopologicalSpace X] {a v : X → Space}
    (ca : Continuous a) (cv : Continuous v) (nz : ∀ x, v x ≠ 0) :
    Continuous (fun x => lineCode (axisLine (a x) (v x))) := by
  apply continuous_pi
  intro y
  exact lineCode_eval_continuous ca cv nz (continuous_const : Continuous (fun _ : X => y))

variable (K : Knot) {τ w L : ℝ} {ι κ : Type*} [Countable ι] [Countable κ]

end
end Tame.Ray.Box

end
