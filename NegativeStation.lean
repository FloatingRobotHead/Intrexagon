module

public import Tame.Statement
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology

theorem negative_station {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
    {a b y t r : ℝ} (ch : Continuous H) (hy : y < 0) (hr : 0 < r)
    (bounds : ∀ f ∈ uIcc a b, 0 < L (H f - P) ∧ L (H f - P) < t)
    (ha : X (H a - P) = 0) (hb : r * L (H b - P) < X (H b - P)) :
    ∃ f ∈ uIcc a b, y < L (H f - P) ∧ 0 < L (H f - P) ∧ L (H f - P) < t ∧
      (X (H f - P) / L (H f - P) - r) * L (H f - P) ∈ uIoo 0
        ((0-r*y) * (t - L (H f - P)) / (t-y)) := by
  let v (f : ℝ) := L (H f - P)
  let x (f : ℝ) := X (H f - P) - r*v f
  let edge (f : ℝ) := (0-r*y) * (t-v f) / (t-y)
  have cv : Continuous v := L.continuous_of_finiteDimensional.comp (ch.sub continuous_const)
  have cx : Continuous x :=
    (X.continuous_of_finiteDimensional.comp (ch.sub continuous_const)).sub (continuous_const.mul cv)
  have ce : Continuous edge := (continuous_const.mul (continuous_const.sub cv)).div_const _
  have pos (f) (hf : f ∈ uIcc a b) : 0 < edge f := by
    obtain ⟨p,q⟩ := bounds f hf
    exact div_pos (mul_pos (sub_pos.mpr (mul_neg_of_pos_of_neg hr hy)) (sub_pos.mpr q))
      (sub_pos.mpr (hy.trans (p.trans q)))
  have left : x a < 0 := sub_neg.mpr (ha.trans_lt (mul_pos hr (bounds a left_mem_uIcc).1))
  obtain ⟨f,hf,lo,hi⟩ := isPreconnected_uIcc _ _ (isOpen_lt continuous_const cx)
    (isOpen_lt cx ce) (fun f hf => (lt_or_ge 0 (x f)).imp_right (fun h => h.trans_lt (pos f hf)))
    ⟨b,right_mem_uIcc,sub_pos.mpr hb⟩ ⟨a,left_mem_uIcc,left.trans (pos a left_mem_uIcc)⟩
  obtain ⟨p,q⟩ := bounds f hf
  refine ⟨f,hf,hy.trans p,p,q,?_⟩
  rw [sub_mul _ r,div_mul_cancel₀ _ p.ne']
  exact mem_uIoo_of_lt lo hi

end Tame.Triangle

end
