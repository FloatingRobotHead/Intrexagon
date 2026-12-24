module

public import Tame.TriangleTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Directions
open Set Filter Topology Triangle

theorem resolve_crossing {A U V W Z D : Space}
    (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (good : markerReady (coeff A U W Z V) (coeff A U W Z D))
    (H : Space →ₗ[ℝ] ℝ) (hd0 : H (D-A) = 0)
    (hz0 : H (Z-A) = 0) {f : ℝ → Space} {s : ℝ} (cf : Continuous f) (eq : f s = W)
    {J : Set ℝ} (approach : s ∈ closure {r | r ∈ J ∧ 0 < H (U-A) * H (f r-A)}) :
    ∃ r ∈ J, Minor.Certified ![A,U,V,f r,Z,D] := by
  have cw : Tendsto f (𝓝 s) (𝓝 W) := eq ▸ cf.tendsto s
  have test := triangle_resolution span good tendsto_const_nhds cw H (H A)
    (sub_eq_zero.mp (by rwa [← map_sub])) (sub_eq_zero.mp (by rwa [← map_sub]))
  obtain ⟨r,⟨jr,side⟩,resolve⟩ :=
    ((mem_closure_iff_frequently.mp approach).and_eventually test).exists
  exact ⟨r,jr,resolve (.inl ⟨rfl,by rwa [←map_sub,←map_sub]⟩)⟩

end Tame.Directions

end
