module

public import ArcAxes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Directions

theorem triangle_frame_of_signs {S G H : Space →ₗ[ℝ] ℝ} {u w z : Space}
    (sw : 0 < S w) (sz : 0 < S z) (gw : G w < 0) (gz : 0 < G z)
    (hw : H w = 0) (hz : H z = 0) (hu : H u ≠ 0) :
    Submodule.span ℝ {u,w,z} = ⊤ ∧
    (∀ x y, S x = S y → G x = G y → H x = H y → x = y) := by
  let X := S w • G - G w • S
  have xw : X w = 0 := by simp [X,mul_comm]
  have xz : X z ≠ 0 :=
    (sub_pos.mpr ((mul_neg_of_neg_of_pos gw sz).trans (mul_pos sw gz))).ne'
  have nz : w ≠ 0 := fun e => sw.ne' (by rw [e,map_zero])
  have nh : H ≠ 0 := fun e => hu (by rw [e]; rfl)
  refine ⟨Arc.span_with_normal hu hw hz nz (Arc.off_span X xw xz)
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp)),fun x y s g h => ?_⟩
  apply Arc.separate_axes nh hw hz xw xz sw.ne' x y s _ h
  simp only [X,LinearMap.sub_apply,LinearMap.smul_apply,s,g]

end Tame.Directions

end
