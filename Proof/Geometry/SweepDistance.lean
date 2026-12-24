module

public import HitTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem sweep_distance {m n k : ℕ} (z : (A.test m n k).S) (i : Bool) :
    |A.mark z i - dist (A.hitPoint i z) (((A.test m n k).base z).val 2)| < (A.R 0).σ / 4 := by
  let D := A.test m n k
  let F := secant K z.val.1.1
  have close : dist (A.hitPoint i z) (F (A.mark z i)) < D.η := by
    have reg : D.Regular := (A.control.marked _).reg
    have fit := (reg.real _ z.property).fit
    have h := reg.interior _ z.property
    unfold ConeTest.strict StrictAt at h
    simp only [sample,model_red,model_blue] at h
    cases i
    · exact (congrArg (fun X => dist X (F (A.mark z false))) fit.red).symm.trans_lt h.1
    exact (congrArg (fun X => dist X (F (A.mark z true))) fit.blue).symm.trans_lt h.2
  have e : dist (F (A.mark z i)) ((D.base z).val 2) = A.mark z i := by
    change dist (secant K _ _) (second K z.val.1.1) = _
    rw [← secant_zero, (secant_isometry K D.ht z.val.1.1).dist_eq, Real.dist_eq, sub_zero]
    exact abs_of_nonneg (D.stationOf i z).property.1
  have d := abs_dist_sub_le (F (A.mark z i)) (A.hitPoint i z) ((D.base z).val 2)
  rw [e, dist_comm (F _)] at d
  exact (d.trans_lt close).trans_le
    ((A.control.common (cell m n k)).2.2.2.2.trans_le A.control.radius_bound)

end
end Tame.Ray.Box.ScaleArray

end
