module

public import PairTail

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {p : ℝ} {μ : ℕ → ℝ} {r : Limit p rev μ z}

theorem Coherent.time_cut (c : Coherent A E rev P r v u) :
    ∃ w : ℚ, ∀ᶠ n in atTop, v n 5 = u 5 ∧
      (if rev then v n 3 < w ∧ (w:ℝ) < v n 4 else v n 4 < w ∧ (w:ℝ) < v n 3) := by
  have x := tendsto_pi_nhds.mp c.cv 3
  have y := tendsto_pi_nhds.mp c.cv 4
  have gaps := c.gaps
  cases rev
  · obtain ⟨w,l,h⟩ := exists_rat_btwn gaps.2.2.2.1.2
    exact ⟨w,c.fixed_end.and ((y.eventually_lt_const l).and (x.eventually_const_lt h))⟩
  obtain ⟨w,l,h⟩ := exists_rat_btwn gaps.2.2.2.1.1
  exact ⟨w,c.fixed_end.and ((x.eventually_lt_const l).and (y.eventually_const_lt h))⟩

end
end Tame.Ray.Box.Mixed.Sweep

end
