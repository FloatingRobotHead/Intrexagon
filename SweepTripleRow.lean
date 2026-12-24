module

public import SweepTripleExtract
public import PentagonLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

theorem frame_base (z : (A.test m n k).S) :
    frame K (A.clock6 z) = ((A.test m n k).base z).val := by
  funext i
  exact six_frame K (A.test m n k).hw (A.test m n k).hs z.val.1 z.val.2.1 z.val.2.2.1 i

def accurate (m n k : ℕ) : Prop :=
  ∀ z : (A.test m n k).S, ∀ b, close K (A.R 0).c (A.p m) (A.μ m n) (A.clock6 z) b (A.mark z b)

theorem row_accurate (m n : ℕ) : ∀ᶠ k in atTop, accurate A m n k := by
  obtain ⟨δ,hδ,near⟩ := uniform K (A.R 0).c (A.p m) (A.μ m n) (A.κ m n)
    (lastStation K) (A.R 0).hc (sq_pos_of_pos (A.sizes m n).2.2.1)
  filter_upwards [A.gap_zero m n δ hδ,A.errors_zero m n hδ] with k gap_lt err
  intro z b
  let D := A.test m n k
  have bt := A.clock_bounds z
  have gap : |A.clock6 z 1 - A.clock6 z 0| < δ := by
    change |z.val.1.1.1.val + (offset D.hw D.hs z.val.1 false).val - z.val.1.1.1.val| < δ
    rw [add_sub_cancel_left,abs_of_nonneg (offset D.hw D.hs z.val.1 false).property.1]
    exact gap_lt z
  have mem : A.mark z b ∈ Icc 0 (lastStation K) := (D.stationOf b z).property
  let e := D.E b z.val.1 (A.mark z b)
  have est := near b _ bt _ mem e gap (err b z.val.1 _ mem)
  rw [collapsed] at est
  unfold close hit
  rw [A.moved_hit z b]
  exact est

end
end Tame.Ray.Box.ScaleArray.Sweep

end
