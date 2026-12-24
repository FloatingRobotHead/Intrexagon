module

public import Tame.Statement
public import Mathlib.Topology.Sequences

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology
noncomputable section
variable {K : Knot} {J : Set Space} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}

theorem rear_limit (cv : Tendsto v atTop (𝓝 u)) (closed : IsClosed J)
    (arc : ∀ n, ∀ f ∈ uIcc (v n 2) (v n 3), K.curve f ∈ J) :
    ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ J := by
  intro f hf
  let clamp (w : Fin 6 → ℝ) := max (min (w 2) (w 3)) (min f (max (w 2) (w 3)))
  have cont : Continuous clamp := ((continuous_apply 2).min (continuous_apply 3)).max
    (continuous_const.min ((continuous_apply 2).max (continuous_apply 3)))
  have eq : clamp u = f := by
    unfold clamp
    rw [min_eq_left hf.2,max_eq_right hf.1]
  have lim := (K.continuous.comp cont).continuousAt.tendsto.comp cv
  have hit : K.curve (clamp u) ∈ J := closed.mem_of_tendsto lim (Eventually.of_forall fun n =>
    arc n _ ⟨le_max_left _ _,max_le min_le_max (min_le_right _ _)⟩)
  rwa [eq] at hit

theorem order_limit {rev : Bool} (cv : Tendsto v atTop (𝓝 u))
    (ord : ∀ n, if rev then StrictMono (v n) ∧ v n 5 < v n 0 + 1
      else StrictAnti (v n) ∧ v n 0 < v n 5 + 1) :
    if rev then Monotone u ∧ u 5 ≤ u 0 + 1 else Antitone u ∧ u 0 ≤ u 5 + 1 := by
  have ct := tendsto_pi_nhds.mp cv
  cases rev
  · exact ⟨isClosed_antitone.mem_of_tendsto cv (Eventually.of_forall fun n => (ord n).1.antitone),
      le_of_tendsto_of_tendsto' (ct 0) ((ct 5).add_const 1) (fun n => (ord n).2.le)⟩
  exact ⟨isClosed_monotone.mem_of_tendsto cv (Eventually.of_forall fun n => (ord n).1.monotone),
    le_of_tendsto_of_tendsto' (ct 5) ((ct 0).add_const 1) (fun n => (ord n).2.le)⟩

end
end Tame.Ray.Box.Mixed.Sweep

end
