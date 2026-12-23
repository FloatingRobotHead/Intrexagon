module

public import Intrexagon.Consequences.Tame.Stability
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace IndependentIntrexagon.Triangle
open Filter Topology
noncomputable section

abbrev Coeff := ℝ × ℝ × ℝ × ℝ
def point (A U W Z : Space) (r : Coeff) :=
  (-r.1) • U + r.2.1 • Z + r.2.2.1 • W - r.2.2.2 • A

def Normal (r : Coeff) : Prop := -r.1 + r.2.1 + r.2.2.1 - r.2.2.2 = 1
def det₃ (u w z : Space) : ℝ :=
  u 0 * (w 1 * z 2 - w 2 * z 1) -
  u 1 * (w 0 * z 2 - w 2 * z 0) +
  u 2 * (w 0 * z 1 - w 1 * z 0)

set_option maxHeartbeats 600000 in
theorem span_of_det₃_ne {u w z : Space} (ne : det₃ u w z ≠ 0) :
    Submodule.span ℝ {u,w,z} = ⊤ := by
  apply top_unique
  intro x _
  apply Submodule.mem_span_triple.mpr
  refine ⟨det₃ x w z / det₃ u w z, det₃ u x z / det₃ u w z, det₃ u w x / det₃ u w z, ?_⟩
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  fin_cases i <;> simp [det₃] <;> ring

variable {A U W Z : Space}
theorem value_of_point (H : Space →ₗ[ℝ] ℝ) (s : ℝ) {r : Coeff} (hn : Normal r) :
    H (point A U W Z r) - s = -r.1*(H U-s) + r.2.1*(H Z-s) +
      r.2.2.1*(H W-s) - r.2.2.2*(H A-s) := by
  simp only [point,map_add,map_sub,map_smul,smul_eq_mul]
  unfold Normal at hn
  linear_combination s * hn

end
end IndependentIntrexagon.Triangle

end
