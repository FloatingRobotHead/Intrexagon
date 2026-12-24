module

public import SweepContradiction
public import SweepTripleRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t : ℝ} {m n k : ℕ}

open Sweep

theorem Persistent.samples (h : Persistent A E rev x y t)
    (seam : A.Seamed) (splice : A.Spliced) (no : ¬ Minor.HasCertificate K) :
    ∀ᶠ m in atTop, ∀ n, ∃ k, ∃ p z : (A.test m n k).S,
      Alternating A E rev t y p z ∧ ScaleArray.Sweep.accurate A m n k := by
  filter_upwards [A.ready] with m ready n
  obtain ⟨k,bounds,rows,acc⟩ := ((h.mixed.sweep_restrict no ready n).and
    ((h.mixed.sweep_records no ready n).and (ScaleArray.Sweep.row_accurate A m n))).exists
  obtain ⟨p,z,a⟩ := h.force_alternating seam splice bounds rows
  exact ⟨k,p,z,a,acc⟩

end
end Tame.Ray.Box.Mixed

end
