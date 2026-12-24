module

public import Intrexagon.BrownLift
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

structure Pinch (f : V → V) (a b : V) (r : ℝ) : Prop where
  cont : Continuous f
  onto : Surjective f
  left : ‖a‖ < r
  right : ‖b‖ < r
  single : ∀ z, z ≠ a → z ≠ b → Simple f z
  fixes : ∀ x, r ≤ ‖x‖ → f x = x

omit [NormedSpace ℝ V] in
theorem Pinch.pos (p : Pinch f a b r) : 0 < r := (norm_nonneg _).trans_lt p.left

omit [NormedSpace ℝ V] in
theorem Pinch.stays (p : Pinch f a b r) (x : V) : ‖f x‖ < r ↔ ‖x‖ < r := by
  constructor
  · intro t
    by_contra! h
    exact h.not_gt (p.fixes _ h ▸ t)
  intro t
  by_contra! h
  have q : x = f x := p.single (f x) (fun e => (ne_of_gt (p.left.trans_le h)) (congrArg norm e))
    (fun e => (ne_of_gt (p.right.trans_le h)) (congrArg norm e)) _ _ rfl (p.fixes _ h)
  exact t.not_ge (q.symm ▸ h)

def node (v : V) (n : ℕ) : V := (n:ℝ) • v

theorem node_zero (v : V) : node v 0 = 0 := by simp [node]

theorem node_succ (v : V) (n : ℕ) : node v (n+1) = node v n + v := by
  simp [node,add_smul]

theorem separate (h : 4*r < ‖v‖) {m n : ℕ} (d : m ≠ n) :
    4*r < dist (node v m) (node v n) := by
  rw [dist_eq_norm,node,node,← sub_smul,norm_smul,Real.norm_eq_abs]
  apply h.trans_le
  apply le_mul_of_one_le_left (norm_nonneg _)
  rcases lt_or_gt_of_ne d with l|l
  · have q : (m:ℝ)+1 ≤ n := by exact_mod_cast l
    linarith [neg_le_abs ((m:ℝ)-n)]
  have q : (n:ℝ)+1 ≤ m := by exact_mod_cast l
  linarith [le_abs_self ((m:ℝ)-n)]

theorem unique_node (h : 4*r < ‖v‖) {m n : ℕ}
    (u : dist x (node v m) < 2*r) (w : dist x (node v n) < 2*r) : m = n := by
  by_contra e
  linarith [separate h e,dist_triangle_left (node v m) (node v n) x]

open scoped Classical

def row (f : V → V) (v : V) (r : ℝ) (x : V) :=
  if e : ∃ n, dist x (node v n) < 2*r then
    f (x - node v e.choose) + node v e.choose else x

namespace Pinch
variable (p : Pinch f a b r) (h : 4*r < ‖v‖)

include h in
theorem at_node (f : V → V) {n : ℕ} (u : dist x (node v n) < 2*r) :
    row f v r x = f (x - node v n) + node v n := by
  have e : ∃ n, dist x (node v n) < 2*r := ⟨n,u⟩
  rw [row,dite_eq_left e,unique_node h e.choose_spec u]

include p in
theorem outside (u : ∀ n, r ≤ dist x (node v n)) : row f v r x = x := by
  unfold row
  split
  next e =>
    rw [p.fixes _ (by rw [← dist_eq_norm]; exact u _),sub_add_cancel]
  rfl

include p h

theorem at_copy (n : ℕ) (w : ‖x‖ < r) :
    row f v r (x + node v n) = f x + node v n := by
  have t : dist (x + node v n) (node v n) < 2*r := by rw [dist_eq_norm,add_sub_cancel_right]; linarith [p.pos]
  rw [at_node h f t,add_sub_cancel_right]

theorem continuous : Continuous (row f v r) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases e : ∃ n, dist x (node v n) < 2*r
  · obtain ⟨n,u⟩ := e
    have t : Continuous (fun y => f (y - node v n) + node v n) :=
      (p.cont.comp (continuous_id.sub continuous_const)).add continuous_const
    apply t.continuousAt.congr
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr u)] with y m
    exact (at_node h f (mem_ball.mp m)).symm
  push Not at e
  apply continuousAt_id.congr
  filter_upwards [ball_mem_nhds x p.pos] with y m
  symm
  apply p.outside
  intro n
  linarith [mem_ball.mp m,e n,dist_triangle_left x (node v n) y,dist_comm x y,dist_comm (node v n) y]

end Pinch
end
end Tame.Brown

end
