module

public import Tame.StraightRecord
public import Tame.ChordGap
public import Tame.TripleLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray
open Set
noncomputable section
variable {K : Knot} {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

theorem no_interleaved_chord {x a y b : ℝ}
    (xa : x < a) (ay : a < y) (yb : y < b) (bx : b < x+1)
    (badA : ¬ segment ℝ (K.curve x) (K.curve a) ⊆ range K.curve)
    (badB : ¬ segment ℝ (K.curve x) (K.curve b) ⊆ range K.curve) :
    ¬ segment ℝ (K.curve x) (K.curve y) ⊆ range K.curve := by
  intro seg
  rcases chord_gap K xa ay yb bx seg with h|h
  · exact badA (((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h).trans seg)
  · exact badB (((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h).trans seg)

theorem Straight.barriers (q : Straight K z a b r s) {x : ℝ} {X : Space}
    (hx : x ≤ 0) (atX : secant K z x = X) :
    (¬ segment ℝ X (travel K (z,a)) ⊆ range K.curve) ∧
    (¬ segment ℝ X (travel K (z,b)) ⊆ range K.curve) := by
  rw [← atX,← q.redHit,← q.blueHit]
  exact ⟨barrier K q.positive q.redProgress hx, barrier K q.positive q.blueProgress hx⟩

theorem Straight.front_barriers (q : Straight K z a b r s) :
    (¬ segment ℝ (first K z) (travel K (z,a)) ⊆ range K.curve) ∧
    (¬ segment ℝ (first K z) (travel K (z,b)) ⊆ range K.curve) :=
  q.barriers (neg_nonpos.mpr (norm_nonneg _)) (secant_first K q.positive z)

theorem Straight.rear_barriers (q : Straight K z a b r s) :
    (¬ segment ℝ (second K z) (travel K (z,a)) ⊆ range K.curve) ∧
    (¬ segment ℝ (second K z) (travel K (z,b)) ⊆ range K.curve) :=
  q.barriers le_rfl (secant_zero K z)

theorem Straight.base_gap (q : Straight K z a b r s) :
    ¬ segment ℝ (first K z) (second K z) ⊆ range K.curve := by
  exact no_interleaved_chord (K := K) (x := z.1.val) (a := z.1.val + a.val)
    (y := z.1.val + z.2.val) (b := z.1.val + b.val)
    (lt_add_of_pos_right _ q.firstGap) (by gcongr; exact q.secondGap)
    (by gcongr; exact q.thirdGap) (by gcongr; exact q.fourthGap)
    q.front_barriers.1 q.front_barriers.2

theorem Straight.hit_gap (q : Straight K z a b r s) :
    ¬ segment ℝ (travel K (z,a)) (travel K (z,b)) ⊆ range K.curve := by
  refine no_interleaved_chord (K := K) (x := z.1.val + a.val) (a := z.1.val + z.2.val)
    (y := z.1.val + b.val) (b := z.1.val + 1)
    (by gcongr; exact q.secondGap) (by gcongr; exact q.thirdGap) (by gcongr; exact q.fourthGap)
    (add_lt_add_left (lt_add_of_pos_right _ q.firstGap) 1) ?_ ?_
  · rw [segment_symm]; exact q.rear_barriers.1
  · rw [K.periodic,segment_symm]; exact q.front_barriers.1

end
end Tame.Ray

end
