module

public import Tame.StandardTorusRadialMatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram.StandardMatch
open Set Real Tame.OneHole.Extraction.SideDiagram TwoStrand
noncomputable section

def angularRay (t : ℝ) : directions := ⟨(cos (2*t),sin (2*t)),cos_sq_add_sin_sq _⟩

theorem alignCentered_smul (a : ℝ) (p : Plane) : alignCentered (a • p)=a • alignCentered p := by
  apply Prod.ext <;> dsimp [alignCentered] <;> ring

private theorem tri_is_outer (t : ℝ) :
    pentagonalRadius (angularRay t)<triangularRadius (angularRay t) ↔ 1/2<cos (2*t) := by
  let p := unalignCentered (angularRay t).val
  have pn := unalign_nonzero (ray_ne (angularRay t))
  have g := gauges_pos pn
  change (pentagonGauge p)⁻¹ < (triangleGauge p)⁻¹ ↔ _
  rw [inv_lt_inv₀ g.2 g.1, (wedge_tests (angularRay t)).1]
  rfl

theorem matched_torus_sheets :
    ∃ F : Plane → Plane, (∀ S : Set Space, AmbientIsotopic S
        ((fun p => liftPoint (F (planar p)) (p 2)) '' S)) ∧
      (∀ t : ℝ, 0≤cos t → F (alignCentered ((triangleGauge (unalignCentered (angularRay t).val))⁻¹ •
        unalignCentered (angularRay t).val))=torusScreen t) ∧
      (∀ t : ℝ, cos t≤0 → F (alignCentered ((pentagonGauge (unalignCentered (angularRay t).val))⁻¹ •
        unalignCentered (angularRay t).val))=torusScreen t) := by
  obtain ⟨F,ambient,marks⟩ := aligned_radial_match
  have both (t : ℝ) :
      F (triangularRadius (angularRay t) • (angularRay t).val) =
        (2 + offset (cos (2*t))) • (angularRay t).val ∧
      F (pentagonalRadius (angularRay t) • (angularRay t).val) =
        (2 - offset (cos (2*t))) • (angularRay t).val := by
    have m := marks (angularRay t)
    change _ = (2 - |offset (cos (2*t))|) • (angularRay t).val ∧
      _ = (2 + |offset (cos (2*t))|) • (angularRay t).val at m
    by_cases outer : 1/2 < cos (2*t)
    · have lt := (tri_is_outer t).mpr outer
      rw [min_eq_right lt.le,max_eq_left lt.le,abs_of_nonneg
        (show 0 ≤ offset (cos (2*t)) from mul_nonneg (by linarith) (sqrt_nonneg _))] at m
      exact m.symm
    have le := le_of_not_gt (fun h => outer ((tri_is_outer t).mp h))
    rw [min_eq_left le,max_eq_right le,abs_of_nonpos
      (show offset (cos (2*t)) ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _)),
      sub_neg_eq_add,← sub_eq_add_neg] at m
    exact m
  refine ⟨F,ambient,?_,?_⟩
  · intro t ct
    have m := (both t).1
    rw [offset_cos,abs_of_nonneg ct,← triple_offset] at m
    rw [alignCentered_smul,align_unalign]
    exact m
  intro t ct
  have m := (both t).2
  rw [offset_cos,abs_of_nonpos ct,mul_neg,sub_neg_eq_add,← triple_offset] at m
  rw [alignCentered_smul,align_unalign]
  exact m

end
end Tame.Diagram.StandardMatch

end
