module

public import ArcAxes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle

theorem slice_frame {E F G M : Space} {H L D : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (off : H M ≠ d) (he : H E = d) (hf : H F = d) (hg : H G = d)
    (line : D F = D G) (apart : D E ≠ D G) (sep : L F ≠ L G) :
    Submodule.span ℝ {M-E,F-E,G-E} = ⊤ ∧
    ∀ x y : Space, H x = H y → L x = L y → D x = D y → x = y := by
  have g : G ≠ F := fun h => sep (congrArg L h.symm)
  have dz : D (G-F) = 0 := by rw [map_sub,line,sub_self]
  have de : D (E-F) ≠ 0 := by rw [map_sub,line]; exact sub_ne_zero.mpr apart
  refine ⟨Arc.span_triangle he hf hg off g (Arc.off_span D dz de),?_⟩
  intro x y height station cross
  have nh : H ≠ 0 := by
    rintro rfl
    exact off he
  exact Arc.separate_axes nh (by simp [hf,hg]) (by simp [he,hf]) dz de
    (show L (G-F) ≠ 0 by rw [map_sub]; exact sub_ne_zero.mpr sep.symm) x y station cross height

end Tame.Triangle

end
