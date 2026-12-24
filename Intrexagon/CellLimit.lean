module

public import Intrexagon.DoubleMetric

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cells
open Set Filter Topology Metric
noncomputable section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def Control (F : ℕ → X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m ≥ n, ∀ x, dist (F n x) (F m x) < ε

omit [MetricSpace X] in
theorem Control.uniform [CompleteSpace Y] {F : ℕ → X → Y}
    (h : Control F) : ∃ f : X → Y, TendstoUniformly F f atTop := by
  have c : UniformCauchySeqOn F atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε e
    obtain ⟨N,t⟩ := eventually_atTop.mp (h ε e)
    refine ⟨N,fun m a n b x _ => ?_⟩
    rcases le_total m n with mn|nm
    · exact t m a n mn x
    rw [dist_comm]
    exact t n b m nm x
  choose f s using fun x => cauchySeq_tendsto_of_complete (c.cauchySeq (mem_univ x))
  exact ⟨f,tendstoUniformlyOn_univ.mp (c.tendstoUniformlyOn_of_tendsto fun x _ => s x)⟩

theorem uniform_pair [CompleteSpace X] [CompleteSpace Y] {H : ℕ → X ≃ₜ Y}
    (a : Control (fun n => H n)) (b : Control (fun n => (H n).symm)) :
    ∃ M : X ≃ₜ Y, TendstoUniformly (fun n => H n) M atTop ∧
      TendstoUniformly (fun n => (H n).symm) M.symm atTop := by
  obtain ⟨f,cf⟩ := a.uniform
  obtain ⟨g,cg⟩ := b.uniform
  have u := cf.continuous (Eventually.of_forall fun n => (H n).continuous).frequently
  have v := cg.continuous (Eventually.of_forall fun n => (H n).symm.continuous).frequently
  refine ⟨⟨⟨f,g,?_,?_⟩,u,v⟩,cf,cg⟩
  · intro x
    exact tendsto_nhds_unique (cg.tendsto_comp v.continuousAt (cf.tendsto_at x))
      (by simp)
  intro y
  exact tendsto_nhds_unique (cf.tendsto_comp u.continuousAt (cg.tendsto_at y))
    (by simp)

end
end Tame.Cells

end
