module

public import Intrexagon.SquareLinear

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z : Plane} {a b r k : ℝ} {g : Plane → ℝ}

theorem radial_dir (h : ‖x‖ ≤ 1) : radial ‖x‖ (annDir x) = x :=
  Turnover.pairClip_back zero_lt_two (sub_nonneg.mpr h) x

theorem radial_one (m : y ∈ Poly.edge) : radial 1 y = y := by
  have h := edge_iff.mp m
  exact (show radial 1 y = radial ‖y‖ (annDir y) by rw [annDir_one h,h]).trans (radial_dir h.le)

theorem radial_cont {α : Type*} [TopologicalSpace α] {u : α → ℝ} {v : α → Plane}
    (a : Continuous u) (b : Continuous v) : Continuous (fun z => radial (u z) (v z)) := by
  unfold radial Turnover.pairClip Turnover.clip
  fun_prop

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type*} {S : Set ι} {u : ι → ℝ} {v : ι → Plane} {w : ι → Y}

theorem radial_form (a : Writes S w u) (b : Writes S w v) :
    Writes S w (fun z => radial (u z) (v z)) :=
  ((Writes.const S w (1:ℝ)).sub a).pairClip _ b

theorem dir_form (b : Writes S w v) : Writes S w (fun z => annDir (v z)) :=
  ((Writes.const _ _ (1:ℝ)).sub b.norm2).pairClip _ b

end
end Tame.Square

end
