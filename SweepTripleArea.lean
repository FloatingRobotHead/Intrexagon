module

public import SweepTripleLimits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

namespace Converges
variable {A U T P V G : ℕ → Space} {μ a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}
  (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
  (l : Space →ₗ[ℝ] ℝ)
include h

theorem anchor_long :
    Tendsto (fun i => l (A i - P i)) atTop (𝓝 (-(a₀*l U₀))) := by
  have hh := (l.continuous_of_finiteDimensional.tendsto _).comp (h.anchor.sub h.first_hit)
  simpa only [Function.comp_apply,sub_add_cancel_left,map_neg,map_smul,smul_eq_mul,
    sub_add_eq_sub_sub,sub_self,zero_sub] using! hh

theorem long_last :
    Tendsto (fun i => l (G i - P i)) atTop (𝓝 ((g₀-a₀) * l U₀)) := by
  have hh := (l.continuous_of_finiteDimensional.tendsto _).comp (h.last_hit.sub h.first_hit)
  simpa only [Function.comp_apply,add_sub_add_left_eq_sub,← sub_smul,map_smul,smul_eq_mul] using! hh

theorem long_middle :
    Tendsto (fun i => l (V i - P i)) atTop (𝓝 ((v₀-a₀) * l U₀)) := by
  have hh := (l.continuous_of_finiteDimensional.tendsto _).comp (h.middle_hit.sub h.first_hit)
  simpa only [Function.comp_apply,add_sub_add_left_eq_sub,← sub_smul,map_smul,smul_eq_mul] using! hh

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep

end
