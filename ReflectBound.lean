module

public import ReflectFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

set_option maxHeartbeats 600000 in
theorem shiftFrame_small (n : Space) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : Corrections, (∀ j y, |r j y| < δ) →
      ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖D.shiftFrame n r i x s‖ < ε := by
  let L := (univ : Set (FrameBase D.τ)) ×ˢ Icc 0 (lastStation K)
  have compact : IsCompact L := isCompact_univ.prod isCompact_Icc
  have both (i : Bool) : ∀ᶠ a : Fin 4 → ℝ in 𝓝 0, ∀ y ∈ L,
      ‖D.shiftFrame n (fun j _ => a j) i y.1 y.2‖ < ε := by
    apply compact.eventually_forall_of_forall_eventually
    intro y _
    apply ((D.shiftFrame_joint n i).norm.tendsto (0,y)).eventually_lt_const
    have eq : correctedFrame n (fun _ _ => 0) (vertices K D.w y.1) = vertices K D.w y.1 := by
      funext j
      simp [correctedFrame]
    change ‖D.shiftFrame n (fun _ _ => 0) i y.1 y.2‖ < ε
    simpa only [shiftFrame,eq,sub_self,norm_zero] using pos
  have all := eventually_all.mpr both
  obtain ⟨δ,pδ,sub⟩ := Metric.mem_nhds_iff.mp all
  refine ⟨δ,pδ,?_⟩
  intro r small i x s hs
  let a := fun j => r j (vertices K D.w x j)
  have mem : a ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff pδ]
    intro j
    rw [Real.norm_eq_abs]
    exact small _ _
  exact sub mem i (x,s) ⟨mem_univ _,hs⟩

end
end Tame.Ray.Box.ConeTest

end
