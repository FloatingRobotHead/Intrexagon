module

public import FullArcSequence
public import FullArcRear

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 5 → ℝ} {q : Fin 6 → ℝ}

theorem Track.straight (h : Track A E rev m k z x q) :
    q 3 ≤ q 4 ∧ (q 3 < q 4 → ∃ l : LineParam,
      ∀ s ∈ Icc (q 3) (q 4), K.curve s ∈ through K l) :=
  rear_line h.mono.tendsto_atTop h.clock

theorem Track.collapsed (h : Track A E rev m k z x q) : q 1 = q 0 := by
  have gap : Tendsto (fun i => |A.clock6 (z i) 1 - A.clock6 (z i) 0|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun i => (h.stage i).gap.le)
      (A.p_zero.comp h.mono.tendsto_atTop)
  have c := tendsto_pi_nhds.mp h.clock
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique ((c 1).sub (c 0)).abs gap))

theorem Track.recovery (h : Track A E rev m k z x q) :
    Tendsto x atTop (𝓝 (projected rev q)) := by
  have pc : Continuous (projected rev) := by
    unfold projected
    cases rev <;> simp only [Bool.false_eq_true,↓reduceIte]
    · exact (fiveTimes_continuous true).comp (continuous_pi fun i => continuous_apply _)
    exact (fiveTimes_continuous false).comp (continuous_pi fun i => continuous_apply _)
  apply ((pc.tendsto _).comp h.clock).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (A.p_zero.comp h.mono.tendsto_atTop)
  rw [dist_comm]
  exact (h.stage i).near.le

theorem Track.lift_limit (h : Track A E rev m k z x q) (u : ℝ) (j : Fin 5) :
    Tendsto (fun i => liftedTime rev u (x i) j) atTop (𝓝 (liftedTime rev u (projected rev q) j)) := by
  have c := tendsto_pi_nhds.mp h.recovery
  unfold liftedTime
  refine Tendsto.add ?_ (tendsto_const_nhds.sub (c 0))
  by_cases l : j = 4
  · simp only [l,↓reduceIte,outsideTime]
    cases rev
    · exact (c 4).add_const 1
    exact (c 4).sub_const 1
  simpa only [l,↓reduceIte] using c j

end
end Tame.Ray.Box.Common

end
