module

public import Tame.TriangleTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc
open Triangle Filter Topology

theorem move_tip {A T S Z W V n : Space}
    (span : Submodule.span ℝ {T-A,Z-A,W-A} = ⊤)
    (good : markerReady (coeff A T Z W S) (coeff A T Z W V))
    {H : Space →ₗ[ℝ] ℝ} (hn : H n = 1)
    (hz : H (Z-A) = 0) (hw : H (W-A) = 0) (hv : H (V-A) = 0)
    {δ : ℝ} (pd : 0 < δ) :
    ∃ x : ℝ, 0 < δ+x ∧ Minor.Certified ![A+x • n,T,S,Z,W,V] := by
  have ht : H (T-A) ≠ 0 := by
    intro h
    have mem : n ∈ Submodule.span ℝ {T-A,Z-A,W-A} := by rw [span]; exact Submodule.mem_top
    obtain ⟨i,k,b,e⟩ := Submodule.mem_span_triple.mp mem
    exact zero_ne_one (by simpa only [←e,map_add,map_smul,h,hz,hw,smul_zero,add_zero] using hn)
  let x (t : ℝ) := -t * H (T-A)
  have cx : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    simpa [x] using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Set.Ioi 0))).neg.mul_const (H (T-A))
  have ca : Tendsto (fun t => A + x t • n) (𝓝[>] 0) (𝓝 A) := by
    simpa only [zero_smul,add_zero] using (cx.smul_const n).const_add A
  have test := triangle_resolution span good ca tendsto_const_nhds H (H A)
    (sub_eq_zero.mp (by rwa [←map_sub])) (sub_eq_zero.mp (by rwa [←map_sub]))
  have dx : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < δ + x t :=
    (cx.const_add δ).eventually_const_lt (by simpa using pd)
  obtain ⟨t,pt,dp,resolve⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (dx.and test)).exists
  refine ⟨x t,dp,resolve (.inr ⟨sub_eq_zero.mp (by rwa [←map_sub]),?_⟩)⟩
  rw [map_add,map_smul,hn,smul_eq_mul,mul_one,add_sub_cancel_left,← map_sub]
  exact (show H (T-A) * x t = -(t * H (T-A)^2) by unfold x; ring).trans_lt
    (neg_neg_of_pos (mul_pos pt (sq_pos_of_ne_zero ht)))

end Tame.Arc

end
