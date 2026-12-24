module

public import PictureEquations

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ}

theorem mark_sep (A : ScaleArray K L) {k : ℕ} (z : (A.test m n k).S) {rev : Bool}
    (lt : A.mark z rev < A.mark z (!rev)) :
    A.mark z rev + (A.R 0).σ ≤ A.mark z (!rev) := by
  have sep := A.sweep_gap z rev
  rw [abs_of_neg (sub_neg.mpr lt)] at sep
  linarith

namespace Cluster
variable (c : A.Cluster m n E a other) {rev : Bool}

theorem station_order_iff : c.StationOrder rev ↔ c.r rev < c.r (!rev) := by
  cases rev <;> exact (A.factor_strictMono c.t).lt_iff_lt

theorem station_gap_late (ord : c.StationOrder rev) : ∀ᶠ k in atTop,
    A.mark (c.z (c.φ k)) rev + (A.R 0).σ ≤ A.mark (c.z (c.φ k)) (!rev) := by
  have near := c.station_order_iff.mp ord
  filter_upwards [(c.cr rev).eventually_lt (c.cr (!rev)) near] with k hk
  exact A.mark_sep _ hk

end Cluster
end
end Tame.Ray.Box.ScaleArray

end
