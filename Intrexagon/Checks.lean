module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.Construction
public meta import Intrexagon.Construction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## CheckMilestones -/
section

#check Tame.Minor.Certified.trefoil
#print axioms Tame.Minor.Certified.trefoil

#check Tame.GridWitness.inscribed
#print axioms Tame.GridWitness.inscribed

#check Tame.HasTrefoilHexagon.dyadic
#print axioms Tame.HasTrefoilHexagon.dyadic

#check Tame.Minor.HasCertificate.dyadic
#print axioms Tame.Minor.HasCertificate.dyadic

#check Tame.Minor.Search.rational_test
#print axioms Tame.Minor.Search.rational_test

#check Tame.Tip.separate
#print axioms Tame.Tip.separate

#check Tame.Clear.ordinary
#print axioms Tame.Clear.ordinary

#check Tame.Level.Covered.ordinary
#print axioms Tame.Level.Covered.ordinary

#check Tame.Level.NearShort.ends
#print axioms Tame.Level.NearShort.ends

#check Tame.Level.after_ends
#print axioms Tame.Level.after_ends

#check Tame.PL.convergent_moves
#print axioms Tame.PL.convergent_moves

#check Tame.Level.MiddleData.eject_compact
#print axioms Tame.Level.MiddleData.eject_compact

#check Tame.Level.MiddleData.eject_exhaustion
#print axioms Tame.Level.MiddleData.eject_exhaustion

#check Tame.Level.PreparedPair.right_weak
#print axioms Tame.Level.PreparedPair.right_weak

#check Tame.Level.PairFrame.of_repairs
#print axioms Tame.Level.PairFrame.of_repairs

#check Tame.Level.JointData.cap
#print axioms Tame.Level.JointData.cap

#check Tame.Level.GuardPlan.remove_high
#print axioms Tame.Level.GuardPlan.remove_high

#check Tame.Level.PairedTip.repairable
#print axioms Tame.Level.PairedTip.repairable

#check Tame.Level.PreparedPair.guarded
#print axioms Tame.Level.PreparedPair.guarded

#check Tame.Level.PreparedPair.right_outer
#print axioms Tame.Level.PreparedPair.right_outer

#check Tame.Level.Tail.split_guard
#print axioms Tame.Level.Tail.split_guard

#check Tame.Level.Tail.two_visits
#print axioms Tame.Level.Tail.two_visits

#check Tame.Level.JointData.exhaust_upper
#print axioms Tame.Level.JointData.exhaust_upper

#check Tame.Level.PreparedPair.right_last
#print axioms Tame.Level.PreparedPair.right_last

#check Tame.Level.finish_ends
#print axioms Tame.Level.finish_ends

#check Tame.Angle.compact_viewers
#print axioms Tame.Angle.compact_viewers

#check Tame.Angle.same_side_returns
#print axioms Tame.Angle.same_side_returns

#check Tame.Angle.graph_of_weak
#print axioms Tame.Angle.graph_of_weak

#check Tame.Angle.weak_order
#print axioms Tame.Angle.weak_order

#check Tame.Angle.weak_central
#print axioms Tame.Angle.weak_central

#check Tame.Angle.Scene.middle
#print axioms Tame.Angle.Scene.middle

#check Tame.Angle.Scene.only_higher
#print axioms Tame.Angle.Scene.only_higher

#check Tame.Angle.Scene.mixed
#print axioms Tame.Angle.Scene.mixed

#check Tame.Angle.box_trace
#print axioms Tame.Angle.box_trace

#check Tame.View.boxes_of_views
#print axioms Tame.View.boxes_of_views

#check Tame.View.BoxAt.regular
#print axioms Tame.View.BoxAt.regular

#check Tame.View.following
#print axioms Tame.View.following

#check Tame.Subdivision.Cell.subdivision
#print axioms Tame.Subdivision.Cell.subdivision

#check Tame.Carrier.total_of_absent
#print axioms Tame.Carrier.total_of_absent

#check Tame.Carrier.exterior_disk
#print axioms Tame.Carrier.exterior_disk

#check Tame.Subdivision.Trim.prescribed
#print axioms Tame.Subdivision.Trim.prescribed

#check Tame.Matching.shrinking
#print axioms Tame.Matching.shrinking

#check Tame.Double.matched_tame
#print axioms Tame.Double.matched_tame

#check Tame.View.chart_criterion
#print axioms Tame.View.chart_criterion

#check Tame.tame_intrexagon_complete
#print axioms Tame.tame_intrexagon_complete

#check Tame.wild_after_ends
#print axioms Tame.wild_after_ends

#check Tame.wild_intrexagon
#print axioms Tame.wild_intrexagon

#check Tame.universal_intrexagon
#print axioms Tame.universal_intrexagon

#check Tame.universal_certificate
#print axioms Tame.universal_certificate

#check Tame.universal_construction
#print axioms Tame.universal_construction

/- Corollaries, input semantics and examples. No further points. -/
#print axioms Tame.inscribed_trefoil
#print axioms Tame.universal_dyadic
#print axioms Tame.universal_intrexagon_six
#print axioms Tame.wild_certificate
#print axioms Tame.universal_cyclic_test
#print axioms Tame.unknot_of_no_certificate
#print axioms Tame.tame_certificate_complete
#print axioms Tame.universal_certified_grids
#print axioms Tame.universal_eventual
#print axioms Tame.universal_termination
#print axioms Tame.universal_rational
#print axioms Tame.wild_termination
#print axioms Tame.common_search
#print axioms Tame.unknot_of_nontermination
#print axioms Tame.Minor.Search.Narrow.valid
#print axioms Tame.Minor.Search.canonical_narrow
#print axioms Tame.Minor.Search.exists_input
#print axioms Tame.Minor.Search.trial_eq
#print axioms Tame.Minor.Search.Valid.reaches_iff
#print axioms Tame.Minor.Search.Polygon.polygon_construction
#print axioms Tame.Minor.Search.Example.example_inscription
#print axioms Tame.Minor.Search.Example.example_points
#print axioms Tame.Minor.Search.unitCircle_range
#print axioms Tame.Minor.Search.unitCircle_all_stages
#print axioms Tame.IsUnknot.tame
#print axioms Tame.IsWild.nontrivial
end

/-! ## Demo -/
section

/-! Run with `lake env lean Demo.lean` after `lake build CheckMilestones`.

At level k, divide the six indices by 2^k to recover the parameters.
Each pair in positions is an edge number and the fractional distance
from its starting vertex. The last array gives exact coordinates.
-/
open Tame.Minor.Search.Example Tame.Minor.Search.Polygon

#eval (result.level, result.index, result.parameters)
#eval positions result
#eval points table result
#check example_inscription
#print axioms example_inscription
#check example_points
#print axioms example_points

namespace Tame.Minor.Search

theorem Hit.unique {O : Oracle} (a b : Hit O) : a = b := by
  rcases a with ⟨i,x,l,e,f⟩
  rcases b with ⟨j,y,m,g,h⟩
  have eq : i = j := le_antisymm
    (le_of_not_gt fun v => by have := f j m v; simp [g] at this)
    (le_of_not_gt fun v => by have := h i l v; simp [e] at this)
  subst j
  cases Option.some.inj (e.symm.trans g)
  rfl

namespace Example

def selected : Sample 3 := ![0,2,3,4,5,7]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
theorem exact_stage : trial (readings table) 3 = some selected := by decide +kernel

def reported : Hit (readings table) :=
  ⟨3,selected,le_rfl,(trial_eq _ _).symm.trans exact_stage,fun _ l u => (u.not_ge l).elim⟩

theorem exact_result : result = reported := result.unique reported

theorem exact_parameters :
    result.parameters = ![0,1/4,3/8,1/2,5/8,7/8] := by
  rw [exact_result]
  funext i
  fin_cases i <;> decide +kernel

def printed : Block ℚ :=
  ![![0,0,1],![1,7/80,-1/20],![7/4,1/160,27/40],
    ![1,-1/2,0],![1,1/4,0],![3/2,-21/160,-17/40]]

theorem exact_points : points table result = printed := by
  rw [exact_result]
  funext i c
  fin_cases i <;> fin_cases c <;> decide +kernel

theorem printed_trefoil : TrefoilHexagon (realPoint ∘ printed) :=
  exact_points ▸ example_points

end Example
end Tame.Minor.Search

#print axioms exact_parameters
#print axioms printed_trefoil
end

end
