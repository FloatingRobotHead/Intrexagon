module

public import SweepTripleRow
public import SweepDistanceBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

def reading (rev : Bool) (p z : (A.test m n k).S) : Triple :=
  let B := ((A.test m n k).base z).val
  let s := stationFactor (A.R 0).c (B 0) (B 2)
  ⟨B 0,B 2,B 3,hit K (A.clock6 p) rev,hit K (A.clock6 z) (!rev),hit K (A.clock6 z) rev,
    s (A.mark p rev),s (A.mark z (!rev)),s (A.mark z rev)⟩

theorem valid_reading (rev : Bool) (p z : (A.test m n k).S) {d : ℝ}
    (long : let B := ((A.test m n k).base z).val
            d ≤ ‖longitudinal (B 0) (B 2) (B 3) (A.p m)‖)
    (ok : accurate A m n k)
    (base : (A.test m n k).base p = (A.test m n k).base z)
    (station : A.mark p (!rev) = A.mark z (!rev))
    (before : A.mark p rev < A.mark p (!rev))
    (after : A.mark z (!rev) < A.mark z rev) :
    Valid (A.p m) rev d A.margin A.upper (A.μ m n) (reading A rev p z) := by
  have shared : frame K (A.clock6 z) = frame K (A.clock6 p) := by
    rw [frame_base,frame_base,base]
  have model := common_frame (ok p rev) (ok z (!rev)) (ok z rev) shared shared
  rw [frame_base,base] at model
  have start := factor_bound A p rev
  have left := factor_gap A p rev before
  have right := factor_gap A z (!rev) (by simpa only [Bool.not_not] using after)
  rw [base] at start
  rw [base,station] at left
  simp only [Bool.not_not] at right
  exact ⟨long,start.1,left,right,(factor_bound A z rev).2,model⟩

end
end Tame.Ray.Box.ScaleArray.Sweep

end
