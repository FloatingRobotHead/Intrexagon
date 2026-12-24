module

public import Intrexagon.RiseBounded

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology PL Turn Stack
noncomputable section

theorem drift_lt {x y a b : ℝ} (lt : x < y) (bd : 2 * dist a b ≤ dist x y) :
    x + a < y + b := by
  rw [← sub_lt_iff_lt_add,add_sub_assoc,← lt_sub_iff_add_lt']
  rw [Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr lt),neg_sub,mul_comm,← le_div_iff₀ zero_lt_two] at bd
  exact ((le_abs_self _).trans bd).trans_lt (div_lt_self (sub_pos.mpr lt) one_lt_two)

theorem drift_pair {x y a b : Z} (h : 2 * dist a b ≤ dist x y) :
    (x.2 = y.2 → x.1 < y.1 → x.1 + a.1 < y.1 + b.1) ∧
    (x.1 + a.1 = y.1 + b.1 → x.2 < y.2 → x.2 + a.2 < y.2 + b.2) := by
  rw [Prod.dist_eq (x := a),mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    max_le_iff,Prod.dist_eq] at h
  constructor
  · intro eq lt
    apply drift_lt lt
    simpa only [eq,dist_self,max_eq_left dist_nonneg] using h.1
  intro eq lt
  have m : dist x.1 y.1 ≤ dist x.2 y.2 := by
    by_contra! g
    have z : dist x.1 y.1 = dist a.1 b.1 := by
      rw [Real.dist_eq,Real.dist_eq,abs_sub_comm a.1,
        sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))]
    rw [max_eq_left g.le,← z,two_mul] at h
    exact (lt_add_of_pos_left _ (dist_nonneg.trans_lt g)).not_ge h.1
  exact drift_lt lt (h.2.trans_eq (max_eq_right m))

theorem horizontal_map {w : Strip → Z} (c : Continuous w)
    {M : ℝ} (bd : ∀ x, ‖w x‖ ≤ M)
    (lip : ∀ x y : Strip, x.1 = y.1 → 2 * dist (w x) (w y) ≤ dist x.2 y.2) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ ∀ x, H x = (x.1,x.2+w x) := by
  have b (x) : |(w x).1| ≤ M ∧ |(w x).2| ≤ M := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using bd x
  obtain ⟨X,a,h⟩ := horizontal_x c.fst (fun x => (b x).1)
    (fun x y e => (drift_pair (lip x y e)).1)
  have step' (x y : Strip) (e : x.1 = y.1) (q : x.2.1 = y.2.1) (lt : x.2.2 < y.2.2) :
      x.2.2 + (w (X.symm x)).2 < y.2.2 + (w (X.symm y)).2 := by
    obtain ⟨u,rfl⟩ := X.surjective x
    obtain ⟨v,rfl⟩ := X.surjective y
    rw [X.symm_apply_apply,X.symm_apply_apply]
    rw [h,h] at e q lt ⊢
    exact (drift_pair (lip u v e)).2 q lt
  obtain ⟨Y,d,k⟩ := horizontal_y (c.snd.comp X.symm.continuous)
    (fun x => (b (X.symm x)).2) step'
  refine ⟨X.trans Y,a.trans d,?_⟩
  intro x
  rw [Homeomorph.trans_apply,k,Function.comp_apply,X.symm_apply_apply,h]
  rfl

end
end Tame.Flow

end
