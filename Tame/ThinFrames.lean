module

public import Tame.FrameImage
public import Tame.ActiveImage
public import Tame.AvoidLevels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w L : ℝ} {ι : Type*} [Countable ι]

theorem active_of_thin {P : Set Space} (closed : IsClosed P)
    (thin : ∀ a b : ℝ, a < b → ∃ t ∈ Icc a b, K.curve t ∉ P)
    {v : Space} (hv : v ∈ range K.curve) (hp : v ∈ P) : v ∈ K.activeImage P := by
  obtain ⟨t,rfl⟩ := hv
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq closed]
  refine ⟨hp,?_⟩
  intro ht
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨s,⟨a,b⟩,out⟩ := thin t (t+ε/2) (by linarith)
  apply out
  refine sub (show s ∈ Metric.ball t ε from ?_)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem vertices_mem (w : ℝ) (x : FrameBase τ) (j : Fin 4) :
    vertices K w x j ∈ range K.curve := by
  fin_cases j
  · exact ⟨x.1.1.val,rfl⟩
  · exact ⟨x.1.1.val + gap w x false,rfl⟩
  · exact ⟨x.1.1.val + x.1.2.val,rfl⟩
  · exact ⟨x.1.1.val + x.1.2.val + gap w x true,rfl⟩

end
end Tame.Ray.Box

end
