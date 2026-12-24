module

public import MovingFibers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter
open scoped RealInnerProductSpace
noncomputable section

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {z : FullBase τ}

def hitTime (z : FullBase τ) (blue : Bool) : ℝ :=
  z.1.1.1.val + (if blue then z.2.2.val else z.2.1.val)

theorem hitTime_continuous (i : Bool) :
    Continuous (fun z : FullBase τ => hitTime z i) := by
  cases i
  · exact continuous_fst.fst.fst.subtype_val.add continuous_snd.fst.subtype_val
  · exact continuous_fst.fst.fst.subtype_val.add continuous_snd.snd.subtype_val

theorem ForwardTuple.hit_height (h : ForwardTuple K hw hs z) (i : Bool)
    (H : Space →ₗ[ℝ] ℝ)
    (eq : H (K.curve (clock w z.1 2) - K.curve (clock w z.1 0)) = 0) :
    H (K.curve (hitTime z i) - K.curve (clock w z.1 0)) = 0 := by
  rw [map_sub,sub_eq_zero,clock_vertices,clock_vertices] at eq
  rw [map_sub,sub_eq_zero,clock_vertices]
  apply height_on_line (h.forget.on_line 0) (h.forget.on_line 2)
    (h.forget.distinct.ne (by decide)) H eq
  cases i
  · exact h.2.2.2.1 2
  exact h.2.2.2.1 5

end
end Tame.Ray.Box

end
