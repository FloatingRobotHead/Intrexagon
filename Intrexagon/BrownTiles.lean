module

public import Intrexagon.BrownRow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}
namespace Pinch
variable (p : Pinch f a b r) (h : 4*r < ‖v‖)
include p h

theorem same (n : ℕ) : dist (row f v r x) (node v n) < r ↔ dist x (node v n) < r := by
  have act (m : ℕ) (e : dist x (node v m) < r) : dist (row f v r x) (node v m) < r := by
    rw [at_node h f (e.trans (by linarith [p.pos])),dist_eq_norm,add_sub_cancel_right,p.stays,
      ← dist_eq_norm]
    exact e
  refine ⟨fun e => ?_,act n⟩
  by_cases m : ∃ i, dist x (node v i) < r
  · obtain ⟨i,w⟩ := m
    have d : i = n := unique_node h ((act i w).trans (by linarith [p.pos]))
      (e.trans (by linarith [p.pos]))
    rwa [← d]
  push Not at m
  rwa [p.outside m] at e

theorem copies (n : ℕ) (k : ‖y‖ < r) :
    row f v r x = y + node v n ↔ ∃ u, ‖u‖ < r ∧ f u = y ∧ x = u + node v n := by
  constructor
  · intro e
    have d : dist x (node v n) < r :=
      (p.same h n).mp (by rw [e,dist_eq_norm,add_sub_cancel_right]; exact k)
    refine ⟨x - node v n,by rwa [← dist_eq_norm],?_,(sub_add_cancel _ _).symm⟩
    rw [at_node h f (d.trans (by linarith [p.pos]))] at e
    exact add_right_cancel e
  rintro ⟨u,l,w,rfl⟩
  rw [p.at_copy h _ l,w]

theorem surj : Surjective (row f v r) := by
  intro z
  by_cases e : ∃ n, dist z (node v n) < r
  · obtain ⟨n,w⟩ := e
    obtain ⟨u,m⟩ := p.onto (z-node v n)
    have l := (p.stays u).mp (by rwa [m,← dist_eq_norm])
    exact ⟨u + node v n,by rw [p.at_copy h n l,m,sub_add_cancel]⟩
  push Not at e
  exact ⟨z,p.outside e⟩

theorem single_row (z : V) (na : ∀ n, z ≠ a + node v n) (nb : ∀ n, z ≠ b + node v n) :
    Simple (row f v r) z := by
  intro x y e d
  by_cases j : ∃ n, dist z (node v n) < r
  · obtain ⟨n,w⟩ := j
    have m : ‖z - node v n‖ < r := by rwa [← dist_eq_norm]
    obtain ⟨u,_,i,rfl⟩ := (p.copies h n m).mp (e.trans (sub_add_cancel _ _).symm)
    obtain ⟨w,_,l,rfl⟩ := (p.copies h n m).mp (d.trans (sub_add_cancel _ _).symm)
    rw [p.single _ (fun c => na n (sub_eq_iff_eq_add.mp c))
      (fun c => nb n (sub_eq_iff_eq_add.mp c)) _ _ i l]
  push Not at j
  have away (u) (k : row f v r u = z) : u = z := by
    have q (n) : r ≤ dist u (node v n) := not_lt.mp
      (fun l => (j n).not_gt (k ▸ (p.same h n).mpr l))
    exact (p.outside q).symm.trans k
  exact (away x e).trans (away y d).symm

theorem bound (x : V) : dist (row f v r x) x < 2*r := by
  by_cases j : ∃ n, dist x (node v n) < r
  · obtain ⟨n,w⟩ := j
    exact lt_of_le_of_lt (dist_triangle_right _ _ (node v n))
      (by linarith [(p.same h n).mpr w])
  push Not at j
  rw [p.outside j,dist_self]
  linarith [p.pos]

theorem proper [ProperSpace V] : IsProperMap (row f v r) := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨p.continuous h,?_⟩
  rw [← cobounded_eq_cocompact,tendsto_norm_atTop_iff_cobounded.symm]
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (b+2*r))] with x w
  have u := p.bound h x
  rw [dist_comm,dist_eq_norm] at u
  change b ≤ ‖row f v r x‖
  linarith [norm_le_norm_sub_add x (row f v r x)]

end Pinch
end
end Tame.Brown

end
