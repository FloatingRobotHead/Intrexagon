module

public import Intrexagon.BrownCancel
public import Intrexagon.MadeBump
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

theorem slide_exists [FiniteDimensional ℝ V] (dim : 1 < Module.finrank ℝ V) (n : a ≠ b)
    (pr : 0 < r) : ∃ v : V, 4*r < ‖v‖ ∧ ∃ H, Slide a b v H := by
  obtain ⟨L,ne⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) n.symm
  have small : Module.finrank ℝ ℝ < Module.finrank ℝ V := by simpa using dim
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L.toLinearMap) small)
  change L w = 0 at hw
  have wp := norm_pos_iff.mpr nw
  let v := (5*r/‖w‖) • w
  have h : 4*r < ‖v‖ := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ wp.ne']
    linarith
  have lv : L v = 0 := by simp [v,hw]
  obtain ⟨B,⟨bB,cB⟩,A,⟨aA,cA⟩,d⟩ :=
    (disjoint_nhds_nhds.mpr ne).exists_mem_filter_basis (closed_nhds_basis _) (closed_nhds_basis _)
  obtain ⟨g,off,active,_⟩ := exists_continuous_zero_one_of_isClosed cB cA d
  let e (x) := -g (L x)
  have c : Continuous e := (g.continuous.comp L.continuous).neg
  have j (x : V) (t : ℝ) : e (x + t • v) = e x := by simp [e,lv]
  have limit (z : V) (i : ℕ) : Tendsto L (𝓝 (z + node v i)) (𝓝 (L z)) := by
    simpa only [node,map_add,map_smul,lv,smul_zero,add_zero] using
      L.continuous.tendsto (z + node v i)
  let H : V ≃ₜ V :=
    { toFun x := x + e x • v
      invFun x := x + (-e x) • v
      left_inv := by intro x; dsimp only; rw [j,neg_smul (e x)]; abel
      right_inv := by intro x; dsimp only; rw [j,neg_smul (e x)]; abel
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨v,h,H,?_,?_⟩
  · intro i
    filter_upwards [((limit a i).eventually (eventually_mem_set.mpr aA))] with x k
    change x + -g (L x) • v = x - v
    rw [show g (L x) = 1 from active k,neg_one_smul,sub_eq_add_neg]
  intro i
  filter_upwards [((limit b i).eventually (eventually_mem_set.mpr bB))] with x k
  change x + -g (L x) • v = x
  rw [show g (L x) = 0 from off k,neg_zero,zero_smul,add_zero]

theorem Pinch.collapse [ProperSpace V] (dim : 1 < Module.finrank ℝ V)
    (p : Pinch f a b r) (n : a ≠ b) : ∃ q, Collapse q f a := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨v,h,H,s⟩ := slide_exists dim n p.pos
  exact p.cancel h s

end
end Tame.Brown

end
