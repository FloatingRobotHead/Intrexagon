module

public import FlatLimitOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Rear Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {f : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

theorem Coherent.flat_bracket_of (c : Coherent A E rev P r v u)
    (h : FlatGeometry A P (longitudinal r.A r.W r.Z p) u f l D X) :
    ∃ w g ep en, FlatBracket A P u w g ep en l D X := by
  let U := longitudinal r.A r.W r.Z p
  have fix : P = r.A + r.a • U := r.fixed_position c.fixed
  obtain ⟨_,cv,cg,cp⟩ := c.contacts
  have coord (a : ℝ) : D (r.A + a • U - P) = a-r.a ∧ X (r.A + a • U - P) = 0 := by
    rw [fix,add_sub_add_left_eq_sub]
    simp only [map_sub,map_smul,smul_eq_mul,show D U = 1 from h.norm,
      show X U = 0 from h.lateral,mul_one,mul_zero,sub_zero,and_self]
  have va : 0 < D (K.curve (u 1)-P) := by
    rw [cv,(coord _).1]
    exact sub_pos.mpr r.order.2.1
  have vb : D (K.curve (u 1)-P) < D (K.curve (u 4)-P) := by
    rw [cv,cg,(coord _).1,(coord _).1]
    exact sub_lt_sub_right r.order.2.2 _
  have ordered : FiveOrder ![u 0,u 1,f,u 4,u 5] := by
    have g := c.gaps
    exact c.insert_rear g.2.2.2.2 g.1 g.2.1 g.2.2.2.1 f h.lift
  exact h.bracket ordered cp (by rw [cv]; exact (coord _).2)
    (by rw [cg]; exact (coord _).2) va vb

end
end Tame.Ray.Box.Mixed.Sweep

end
