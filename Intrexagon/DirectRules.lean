module

public import Intrexagon.ConeCover

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {R : ℝ → ℝ → Prop} {F : Set Strip} {D K : Set Z} {s t : ℝ} {u : Z}
  {x : Strip} {M : Strip ≃ₜ Strip}
theorem UniformAt.sweep (a : UniformAt f (Icc s t) R u) (l : s < t)
    (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (q : Thin f (Icc s t) u) (cf : IsClosed F) (fr : Free f (Icc s t) F u)
    (e : Graph.Thin (bad f (Icc s t) R)) :
    ∃ ρ > 0, ∀ K D, IsCompact K → K ⊆ D → IsOpen D → D ⊆ ball u ρ →
      ∃ M, Sweep f (Icc s t) R F D K M := by
  obtain ⟨ι,b,A,h,r,p,stage,_⟩ := a.seeded l c c j q cf fr Subset.rfl
    (fun _ _ => .rfl) (fun _ => True) (fun _ _ => ⟨univ,univ_mem,fun _ _ => trivial⟩)
  exact ⟨r,p,fun _ _ k s o d => stage.sweep e k s o d⟩

end
end Tame.Clear

end
