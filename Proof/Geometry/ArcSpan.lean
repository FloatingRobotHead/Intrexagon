module

public import ArcAxes
public import Tame.TriangleTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc
open Triangle

theorem full_span {A T S Z W : Space} {H F G : Space →ₗ[ℝ] ℝ} {d e : ℝ}
    (ha : H A ≠ d) (ht : H T = d) (hs : H S = d) (hz : H Z = d)
    (ft : F T = e) (fs : F S = e) (fz : F Z ≠ e) (gt : G S ≠ G T)
    {r : Coeff} (nr : Normal r) (ev : point A T Z W r = S) :
    Submodule.span ℝ {T-A,Z-A,W-A} = ⊤ := by
  let M := Submodule.span ℝ {T-A,Z-A,W-A}
  have t : T-A ∈ M := Submodule.subset_span (by simp)
  have u : Z-A ∈ M := Submodule.subset_span (by simp)
  have srel : S-A ∈ M := by
    rw [← ev,point_sub _ _ _ _ nr]
    exact Submodule.mem_span_triple.mpr ⟨_,_,_,rfl⟩
  have ne : S-T ≠ 0 := sub_ne_zero.mpr fun h => gt (congrArg G h)
  have sep : Z-T ∉ Submodule.span ℝ {S-T} :=
    off_span F (by simp [fs,ft]) (by rw [map_sub,ft]; exact sub_ne_zero.mpr fz)
  exact span_with_normal (H := H) (by rw [map_sub,ht]; exact sub_ne_zero.mpr ha.symm)
    (by simp [hs,ht]) (by simp [hz,ht]) ne sep t
    (by simpa using M.sub_mem srel t) (by simpa using M.sub_mem u t)

end Tame.Arc

end
