module

public import CommonNarrowRear

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle ScaleArray
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b ε : ℝ}

theorem far_narrow (ready : A.Ready m) (no : ¬ Minor.HasCertificate K) (n : ℕ)
    (E : PlaneEquation A.P) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ rev (z : (A.test m n k).S), Marked A E rev z →
      A.mark z (!rev) < A.mark z rev ∧
      let q := if rev then A.projectFive z false 4 5 else A.projectFive z true 0 1
      ∃ v, dist v q < ε ∧ v 0 = q 0 ∧ v 4 = q 4 ∧
        Cluster.Rebuilt (K := K) E (!rev) v ∧ K.curve (v 2) ∈ A.J ∧ K.curve (v 3) ∈ A.J ∧
          (K.curve (q 3) ∉ K.activeImage A.P → K.curve (v 3) ∉ K.activeImage A.P) ∧
          Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) (A.narrowBound m) := by
  refine eventually_all.mpr fun rev => ?_
  apply marked_tail rev
  intro c ei ej
  obtain ⟨ht,pic⟩ := ready n c
  obtain ⟨r,station,pen⟩ := pic
  by_cases eq : r = rev
  · subst r
    filter_upwards [not_near rev c ei ej ht ⟨pen.choose⟩ no] with k miss h
    exact (miss h).elim
  have er : r = !rev := by cases r <;> cases rev <;> simp_all only [Bool.not_true,Bool.not_false]
  subst r
  have label : c.i = 4 ∨ c.j = 1 := by rw [ei,ej]; cases rev <;> decide
  let p := fiveTimes c.t (!rev)
  let U := Metric.ball p (ε/2)
  have hu : U ∈ 𝓝 p := Metric.ball_mem_nhds _ (half_pos he)
  filter_upwards [narrow_rear c label ht (!rev) pen U hu,
    (c.actual_conv (!rev)).eventually (eventually_mem_set.mpr hu),c.station_gap_late station]
    with k recov near gap _
  rw [Bool.not_not] at gap
  refine ⟨(lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap,?_⟩
  obtain ⟨v,vin,⟨vi,vj⟩,reb,w,z⟩ := recov
  have d : dist v (c.actualFive (!rev) k) < ε :=
    (dist_triangle_right _ _ p).trans_lt ((add_lt_add (Metric.mem_ball.mp vin)
      (Metric.mem_ball.mp near)).trans_eq (add_halves _))
  unfold Cluster.actualFive at vi vj d z
  rw [ei,ej] at vi vj d z
  cases rev
  · exact ⟨v,d,vj,vi,reb,w,z⟩
  exact ⟨v,d,vi,vj,reb,w,z⟩

end
end Tame.Ray.Box.Common

end
