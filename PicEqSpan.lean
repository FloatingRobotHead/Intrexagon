module

public import ArcAxes
public import PicEqOrder
public import PlanarPentagon

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
noncomputable section

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem rank_two {rev : Bool} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Triangle.Pentagon (K.curve ∘ fiveTimes c.t rev)) (ne : ¬ c.exception) :
    Triangle.StrictAt (K.curve ∘ fiveTimes c.t rev) M := by
  have on (j) : H (K.curve (c.t j)) = d := by
    have h := c.on_plane j
    rw [eqn] at h
    exact h
  obtain ⟨diff,fg,gf⟩ := c.line_cases.resolve_left ne
  refine ⟨pen,?_⟩
  simp only [Function.comp_apply,curve_fiveTimes]
  cases rev
  · exact Arc.span_triangle (on 0) (on 3) (on 4) off diff fg
  · exact Arc.span_triangle (on 0) (on 4) (on 3) off diff.symm gf

end ScaleArray.Cluster
end
end Tame.Ray.Box

end
