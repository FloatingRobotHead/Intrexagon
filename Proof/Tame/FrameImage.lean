module

public import Tame.BoxGaps
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

def vertices (w : ℝ) (x : FrameBase τ) : Fin 4 → Space :=
  ![first K x.1, K.curve (x.1.1.val + gap w x false), second K x.1,
    K.curve (x.1.1.val + x.1.2.val + gap w x true)]

def clock (w : ℝ) (x : FrameBase τ) : Fin 4 → ℝ :=
  ![start x false,start x false + gap w x false,start x true,start x true + gap w x true]

theorem clock_continuous (w : ℝ) (j : Fin 4) :
    Continuous (fun x : FrameBase τ => clock w x j) := by
  fin_cases j
  · exact start_continuous false
  · exact (start_continuous false).add (gap_continuous w false)
  · exact start_continuous true
  · exact (start_continuous true).add (gap_continuous w true)

theorem clock_vertices (w : ℝ) (x : FrameBase τ) (j : Fin 4) :
    K.curve (clock w x j) = vertices K w x j := by fin_cases j <;> rfl

theorem vertices_continuous (w : ℝ) : Continuous (vertices K (τ := τ) w) := by
  apply continuous_pi
  intro j
  simp_rw [← clock_vertices]
  exact K.continuous.comp (clock_continuous w j)

theorem vertices_seam (w : ℝ) (d : Icc τ (1-τ)) (u : Bool → Time) :
    vertices K w (topEdge d,u) = vertices K w (bottom d,u) := by
  have base (i : Bool) :
      K.curve (start (topEdge d,u) i) = K.curve (start (bottom d,u) i) := by
    rw [start_seam,K.periodic]
  have tip (i : Bool) :
      K.curve (start (topEdge d,u) i + gap w (topEdge d,u) i) =
      K.curve (start (bottom d,u) i + gap w (bottom d,u) i) := by
    rw [start_seam,add_right_comm _ (1 : ℝ),K.periodic]
    rfl
  funext i
  fin_cases i
  · exact base false
  · exact tip false
  · exact base true
  · exact tip true

end
end Tame.Ray.Box

end
