module
public import GeneralPosition

@[expose] public section
namespace WeakSakuma.Position
open Matrix
noncomputable section

theorem vol_cycle (u v w : R3) : vol u v w = vol v w u := by
  rw [vol_axes,vol_axes,triple_product_permutation]

theorem vol_rev (u v w t : R3) : vol (u - v) w t = -vol (v - u) w t := by
  rw [vol_axes,vol_axes,← neg_sub v u,map_neg,neg_dotProduct]

theorem vol_repeat (u v : R3) : vol u v v = 0 := by rw [vol_axes,cross_self,dotProduct_zero]

theorem volume_coordinates {U V W X : R3} {s t r : ℝ}
    (eq : X = s • U + t • V - r • W) (h : vol U V W ≠ 0) :
    vol X V W / vol U V W = s ∧ vol U X W / vol U V W = t ∧
      -(vol U V X / vol U V W) = r := by
  rw [vol_cycle U X W,vol_cycle U V X,vol_cycle V X U,eq,
    div_eq_iff h,div_eq_iff h,← neg_div,div_eq_iff h]
  simp only [vol_axes,map_sub,map_add,map_smul,sub_dotProduct,add_dotProduct,smul_dotProduct,
    dot_self_cross,dot_cross_self,smul_eq_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub,neg_neg]
  rw [triple_product_permutation (axes V) (axes W) (axes U),
    triple_product_permutation (axes W) (axes U) (axes V)]
  simp

theorem transverse_zero {U V W : R3} {s t r : ℝ}
    (h : vol U V W ≠ 0) (eq : (0 : R3) = s • U + t • V - r • W) :
    s = 0 ∧ t = 0 ∧ r = 0 := by
  simpa [vol_axes,eq_comm] using volume_coordinates eq h

end
end WeakSakuma.Position
end
