module

public import SweepCrossing
public import SliceFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Topology Triangle
noncomputable section
variable {C : Set Space} {P M O : Space} {H l x : Space →ₗ[ℝ] ℝ} {d : ℝ}

theorem behind_of_exclusion (off : H O ≠ d) (plane : ∀ F ∈ C, H F = d)
    (hp : H P = d) (hm : H M = d)
    (front : l (M-P) < 0) (axis : x (M-P) = 0) (side : ∃ A ∈ C, x (A-P) < 0)
    (excluded : ∀ F ∈ C, P ∉ segment ℝ M F) :
    ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0 := by
  obtain ⟨A,ha,neg⟩ := side
  rw [map_sub] at axis front neg
  have h := sub_neg.mp front
  have inj := (slice_frame (L := l) (D := x) off (plane A ha) hm hp
    (sub_eq_zero.mp axis) (sub_neg.mp neg).ne h.ne).2
  intro F hf on
  rw [map_sub] at on ⊢
  by_contra! bad
  have a : 0 < l P - l M := sub_pos.mpr h
  have b : 0 < l F - l M := sub_pos.mpr (h.trans_le (sub_nonneg.mp bad))
  apply excluded F hf
  rw [segment_eq_image']
  refine ⟨(l P-l M)/(l F-l M),⟨(div_pos a b).le,
    (div_le_one b).mpr (sub_le_sub (sub_nonneg.mp bad) le_rfl)⟩,?_⟩
  apply inj
  · rw [map_add,map_smul,map_sub,plane F hf,hm,hp,sub_self,smul_zero,add_zero]
  · rw [map_add,map_smul,map_sub,smul_eq_mul,div_mul_cancel₀ _ b.ne',add_sub_cancel]
  rw [map_add,map_smul,map_sub,sub_eq_zero.mp on,sub_eq_zero.mp axis,sub_self,smul_zero,add_zero]

end
end Tame.Ray.Box.ScaleArray.Sweep

end
