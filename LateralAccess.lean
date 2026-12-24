module

public import Straddling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology Ray.Box.Rear

theorem straddle_access {K : Knot} {P : Set Space} {X : Space →ₗ[ℝ] ℝ}
    {a : ℝ} {O : Space} {t : ℝ} (xo : X O = a) (xt : X (K.curve t) = a)
    (some : ∃ p ∈ P, X p ≠ a) (str : Straddles K P O t) :
    (∀ᶠ u in 𝓝 t, K.curve u ∈ P) ∧ (∃ᶠ u in 𝓝 t, X (K.curve u) < a) ∧
      (∃ᶠ u in 𝓝 t, a < X (K.curve u)) := by
  obtain ⟨p,hp,off⟩ := some
  have both := str.2 X (by rw [map_sub,xt,xo,sub_self])
    ⟨p,hp,by rw [map_sub,xo]; exact sub_ne_zero.mpr off⟩
  refine ⟨mem_interior_iff_mem_nhds.mp str.1,?_,?_⟩
  · intro never
    obtain ⟨u,hu,_,neg⟩ := (both _ never).1
    rw [map_sub,xo] at neg
    exact hu (sub_neg.mp neg)
  · intro never
    obtain ⟨u,hu,_,pos⟩ := (both _ never).2
    rw [map_sub,xo] at pos
    exact hu (sub_pos.mp pos)

end Tame.Triangle

end
