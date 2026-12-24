module

public import FullArcRay
public import SweepRearGrowth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Metric Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

theorem rear_line {m k : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {z : ∀ i, (A.test (m i) 0 (k i)).S} {q : Fin 6 → ℝ}
    (cv : Tendsto (fun i => A.clock6 (z i)) atTop (𝓝 q)) :
    q 3 ≤ q 4 ∧ (q 3 < q 4 → ∃ l : LineParam,
      ∀ s ∈ Icc (q 3) (q 4), K.curve s ∈ through K l) := by
  have le : q 3 ≤ q 4 := by
    apply le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp cv 3) (tendsto_pi_nhds.mp cv 4)
    exact fun i => (A.clock_order (z i)).2.2.1.le
  refine ⟨le,fun lt => ?_⟩
  have small : Tendsto (fun i => 2 * rate A.H (m i)) atTop (𝓝 0) := by
    simpa using ((rate_tendsto A.H).comp hm).const_mul 2
  obtain ⟨l,h⟩ := ScaleArray.rear_growth_limit (tendsto_pi_nhds.mp cv 3)
    (tendsto_pi_nhds.mp cv 4) small (fun i => A.rear_growth (z i))
  exact ⟨l,by simpa only [add_sub_cancel] using arc_of_zero (sub_pos.mpr lt) (abs_nonpos_iff.mp h)⟩

end
end Tame.Ray.Box.Common

end
