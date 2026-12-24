module

public import Tame.StandardTorusMatching
public import Tame.StandardTorusProfiles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram.StandardMatch
open Set Real OneHole.Extraction.SideDiagram TwoStrand
noncomputable section

noncomputable def undoRay (t : ℝ) := unalignCentered (cos (2*t),sin (2*t))

noncomputable def sheetPoint (g : Plane → ℝ) (t : ℝ) : Plane := (g (undoRay t))⁻¹ • undoRay t

theorem undoRay_ne (t : ℝ) : undoRay t ≠ 0 :=
  unalign_nonzero (ray_ne ⟨(cos (2*t),sin (2*t)),cos_sq_add_sin_sq _⟩)

theorem sheet_gauge (t : ℝ) :
    triangleGauge (sheetPoint triangleGauge t)=1 ∧ pentagonGauge (sheetPoint pentagonGauge t)=1 := by
  obtain ⟨ht,hp⟩ := gauges_pos (undoRay_ne t)
  unfold sheetPoint
  rw [(gauges_smul _ (inv_nonneg.mpr ht.le)).1,(gauges_smul _ (inv_nonneg.mpr hp.le)).2]
  simp [ht.ne',hp.ne']

private theorem sheet_side {g : Plane → ℝ} {t : ℝ} (pg : 0<g (undoRay t)) :
    (0 ≤ sin (2*t) ↔ (sheetPoint g t).1 ≤ (sheetPoint g t).2) ∧
    (sin (2*t) ≤ 0 ↔ (sheetPoint g t).2 ≤ (sheetPoint g t).1) := by
  have key := congrArg Prod.snd (align_unalign (cos (2*t),sin (2*t)))
  change √3*((undoRay t).2-(undoRay t).1)=sin (2*t) at key
  have v : 0 < √3 := by positivity
  change (_ ↔ (g (undoRay t))⁻¹*(undoRay t).1≤(g (undoRay t))⁻¹*(undoRay t).2) ∧
    (_ ↔ (g (undoRay t))⁻¹*(undoRay t).2≤(g (undoRay t))⁻¹*(undoRay t).1)
  rw [mul_le_mul_iff_right₀ (inv_pos.mpr pg),mul_le_mul_iff_right₀ (inv_pos.mpr pg),←key,
    mul_nonneg_iff_of_pos_left v,sub_nonneg]
  exact ⟨Iff.rfl,by rw [← not_lt,mul_pos_iff_of_pos_left v,not_lt,sub_nonpos]⟩

theorem sheet_sides (t : ℝ) :
    (0≤sin (2*t) ↔ (sheetPoint triangleGauge t).1≤(sheetPoint triangleGauge t).2) ∧
    (sin (2*t)≤0 ↔ (sheetPoint triangleGauge t).2≤(sheetPoint triangleGauge t).1) ∧
    (0≤sin (2*t) ↔ (sheetPoint pentagonGauge t).1≤(sheetPoint pentagonGauge t).2) ∧
    (sin (2*t)≤0 ↔ (sheetPoint pentagonGauge t).2≤(sheetPoint pentagonGauge t).1) := by
  obtain ⟨ht,hp⟩ := gauges_pos (undoRay_ne t)
  exact ⟨(sheet_side ht).1,(sheet_side ht).2,sheet_side hp⟩
end
end Tame.Diagram.StandardMatch

end
