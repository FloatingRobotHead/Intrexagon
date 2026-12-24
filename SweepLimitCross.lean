module

public import SweepTripleExtract

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

variable {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple}
  {P : Space}

theorem Limit.fixed_position (s : Limit p b μ z) (fixed : ∀ i, (z i).P = P) :
    P = s.A + s.a • longitudinal s.A s.W s.Z p := by
  have cp : Tendsto (fun i => (z (s.φ i)).P) atTop (𝓝 P) := by
    simp only [fixed]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique cp s.tracks.first_hit

end
end Tame.Ray.Box.ScaleArray.Sweep

end
