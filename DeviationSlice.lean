module

public import RatioSlice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology Set

private theorem between_by_sign {a b x : ℝ} (ha : 0 < a * x) (hb : 0 < (b-a) * x) :
    a ∈ uIoo 0 b := by
  rcases mul_pos_iff.mp ha with ⟨pa,px⟩ | ⟨na,nx⟩
  · exact mem_uIoo_of_lt pa (sub_pos.mp (pos_of_mul_pos_left hb px.le))
  · exact mem_uIoo_of_gt (sub_neg.mp (neg_of_mul_pos_left hb nx.le)) na

theorem fixed_deviation_slice {ℓ x V T u : ℝ} {ι : Type*} {F : Filter ι} {v t q r : ι → ℝ}
    (hV : 0 < V) (hVT : V < T) (hx : x ≠ 0)
    (cv : Tendsto v F (𝓝 V)) (ct : Tendsto t F (𝓝 T))
    (cq : Tendsto q F (𝓝 0)) (cr : Tendsto r F (𝓝 0))
    (hu : 0 < u) (hy : u * ℓ < V) :
    ∀ᶠ n in F, 0 < (q n - r n)*x → u * ℓ < v n ∧ 0 < v n ∧ v n < t n ∧
      (q n - r n) * v n ∈ uIoo 0
        ((u*x - r n * (u*ℓ)) * (t n - v n) / (t n - u*ℓ)) := by
  have hden := sub_pos.mpr (hy.trans hVT)
  have right : Tendsto
      (fun n => (u*x - r n * (u*ℓ)) * (t n - v n) / (t n - u*ℓ))
      F (𝓝 (u*x * (T-V) / (T-u*ℓ))) := by
    simpa only [zero_mul,sub_zero] using!
      (((tendsto_const_nhds (x := u*x)).sub (cr.mul_const (u*ℓ))).mul (ct.sub cv)).div
        (ct.sub (tendsto_const_nhds (x := u*ℓ))) hden.ne'
  have left : Tendsto (fun n => (q n - r n) * v n) F (𝓝 0) := by
    simpa only [sub_zero,zero_mul] using (cq.sub cr).mul cv
  have away : 0 < (u*x * (T-V) / (T-u*ℓ) - 0) * x := by
    rw [sub_zero,div_mul_eq_mul_div,mul_right_comm (u*x),mul_assoc u]
    exact div_pos (mul_pos (mul_pos hu (mul_self_pos.mpr hx)) (sub_pos.mpr hVT)) hden
  filter_upwards [cv.eventually_const_lt hy,cv.eventually_const_lt hV,cv.eventually_lt ct hVT,
    ((right.sub left).mul_const x).eventually_const_lt away] with n hyv hv hvt hb hs
  refine ⟨hyv,hv,hvt,between_by_sign ?_ hb⟩
  rw [mul_right_comm]
  exact mul_pos hs hv

end Tame.Triangle

end
