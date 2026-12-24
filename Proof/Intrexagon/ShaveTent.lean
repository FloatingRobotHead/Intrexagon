module

public import Intrexagon.CutRaise

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {x y : R3} {g : R3 → ℝ} {a e : Plane → R3}
open Coat
variable {r : ℝ}

theorem capped_tent (p : 0 < r) (c : ContinuousOn g (closedBall 0 r))
    (w : Form (closedBall 0 r) g)
    (m : ∀ x y : R3, x.2 = y.2 → g x = g y) :
    ∃ G : R3 ≃ₜ R3, PL.Both G ∧ (∀ y, (G y).2 = y.2) ∧
      (∀ y, y.1 ≤ (G y).1) ∧ (∀ y, y.1 < (G y).1 ↔ y ∈ ball 0 r ∧ 0 < g y) := by
  let h (x : R3) := min (tent 0 r x) (max 0 (g x))
  have nn (x) : 0 ≤ h x := le_min (le_max_left _ _) (le_max_left _ _)
  have ub (x) : h x ≤ tent 0 r x := min_le_left _ _
  have off : EqOn h (fun _ => 0) (ball (0:R3) r)ᶜ := by
    intro y t
    have a : r ≤ dist y ((0:ℝ),(0:Plane)) := not_lt.mp t
    exact le_antisymm ((ub _).trans (not_lt.mp (mt Flow.halfMargin_pos.mp a.not_gt))) (nn y)
  have un : (univ : Set R3) = closedBall 0 r ∪ (ball 0 r)ᶜ :=
    by
      symm; exact eq_univ_of_forall fun y => or_iff_not_imp_left.mpr fun m => mt (@ball_subset_closedBall _ _ _ _ y) m
  have v := tent_cont (0:Plane) r
  have ch : Continuous h := by
    rw [← continuousOn_univ,un]
    exact (show ContinuousOn h (closedBall 0 r) from by unfold h; fun_prop).union_of_isClosed
      (continuousOn_const.congr off) isClosed_closedBall isOpen_ball.isClosed_compl
  have q := Writes.ident (univ : Set R3) id
  have s := (Writes.const univ (id : R3 → R3) r).sub q.norm3
  have a : Form univ (tent (0:Plane) r) :=
    ((Writes.const univ id 0).mx (s.mul (1/2))).congr (fun y _ => by
      change max 0 ((1/2)*(r-‖y‖)) = _
      rw [Coat.tent,Flow.halfMargin,show ((0:ℝ),(0:Plane)) = (0:R3) from rfl,dist_zero_right,one_div,
        div_eq_mul_inv,mul_comm])
  have ph : Form univ h := by
    rw [un]
    exact ((a.mono (subset_univ _)).mn ((Writes.const _ id 0).mx w)).join
      ((Writes.const _ id 0).congr off.symm)
  have bound (x) : |h x| ≤ r := by
    rw [abs_of_nonneg (nn x)]
    exact (ub x).trans (Flow.halfMargin_le p.le dist_nonneg)
  have rise (x y : R3) (e : x.2 = y.2) (t : x.1 < y.1) : x.1 + h x < y.1 + h y := by
    unfold h
    rw [m x y e,add_min,add_min]
    exact min_lt_min (tent_rise 0 r x y e t) (add_lt_add_left t _)
  obtain ⟨G,_,j⟩ := Flow.rising_product ch bound rise
  refine ⟨G,inverse_both (((q.fst.add ph).prod q.snd).congr
    (fun y _ => (j _).symm)),fun y => by rw [j],fun y => ?_,fun y => ?_⟩
  · rw [j]
    exact le_add_of_nonneg_right (nn _)
  simp only [j,lt_add_iff_pos_right,h,lt_min_iff,Coat.tent,Flow.halfMargin_pos,
    lt_max_iff,lt_self_iff_false,false_or,show ((0:ℝ),(0:Plane)) = (0:R3) from rfl,mem_ball]

end
end Tame.Cut

end
