module

public import SweepTripleSlopes
public import Tame.ColorPair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section
variable {C : Set Space} {P : Space} {x : Space →ₗ[ℝ] ℝ}

theorem straddle_of_blend {W Z : Space} {p : ℝ} (hw : W ∈ C) (hz : Z ∈ C)
    (hp : 0 < p) (hs : p < 1) (blend : x ((1-p) • W + p • Z - P) = 0)
    (off : x (Z-W) ≠ 0) :
    (∃ A ∈ C, x (A-P) < 0) ∧ (∃ B ∈ C, 0 < x (B-P)) := by
  have a : x (W-P) = -p * x (Z-W) := by
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at blend ⊢
    linear_combination blend
  have b : x (Z-P) = (1-p) * x (Z-W) := by
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at blend ⊢
    linear_combination blend
  rcases off.lt_or_gt with h|h
  · exact ⟨⟨Z,hz,b.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hs) h)⟩,
      ⟨W,hw,a.symm ▸ mul_pos_of_neg_of_neg (neg_lt_zero.mpr hp) h⟩⟩
  exact ⟨⟨W,hw,a.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) h)⟩,
    ⟨Z,hz,b.symm ▸ mul_pos (sub_pos.mpr hs) h⟩⟩

end
end Tame.Ray.Box.ScaleArray.Sweep

end
