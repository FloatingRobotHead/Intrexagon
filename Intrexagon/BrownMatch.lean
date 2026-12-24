module

public import Intrexagon.BrownPoles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma.Puncture
variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  {F : X → OnePoint V} {w : V}

theorem DoubleMap.matching (d : DoubleMap F (↑(0:V)) ∞) (dim : 1 < Module.finrank ℝ V)
    (E : X ≃ₜ OnePoint V) (ne : w ≠ 0)
    (g : ∀ᶠ y in 𝓝 (↑w : OnePoint V), F (E.symm y) = y) :
    ∃ H : X ≃ₜ OnePoint V, ∀ x, ∀ u : V, ‖u‖ = 1 → F x = ↑u → H x = ↑u := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  let h := involution w
  have k : h.symm ∞ = ↑w := h.symm_apply_eq.mpr (swap_self w).symm
  have u : h ↑(0:V) ≠ ∞ := fun e => ne (OnePoint.coe_injective
    (h.injective ((swap_self w).trans e.symm)))
  have v : h ∞ ≠ ∞ := fun e => OnePoint.coe_ne_infty w
    (h.injective ((swap_self w).trans e.symm))
  have a : Tendsto h.symm (𝓝 ∞) (𝓝 (↑w : OnePoint V)) := by
    rw [← k]; exact h.symm.continuous.tendsto _
  have l : ∀ᶠ z in 𝓝 ∞, h (F ((h.symm.trans E.symm) z)) = z := by
    filter_upwards [a.eventually g] with z e
    rw [Homeomorph.trans_apply,e,h.apply_symm_apply]
  obtain ⟨_,p⟩ := d.resolve dim (OnePoint.coe_ne_infty _) _ _ u v l
  obtain ⟨_,q⟩ := d.swap.resolve dim (OnePoint.infty_ne_coe _) _ _ v u l
  obtain ⟨_,A⟩ := d.half p (squeezeN V)
  obtain ⟨_,B⟩ := d.swap.half q (squeezeS V)
  have n : (↑(0:V) : OnePoint V) ∉ south V :=
    not_not.mpr (mem_image_of_mem _ (mem_ball_self zero_lt_one))
  have m : (∞ : OnePoint V) ∉ north V := by simp [north]
  obtain ⟨H,i⟩ := sew A B d.cont (northClosed _) (southClosed _) (poles _) n m
  refine ⟨H,fun x y b e => (i _ ?_).trans e⟩
  rw [e,north,south,mem_inter_iff,mem_compl_iff,OnePoint.coe_injective.mem_set_image,
    OnePoint.coe_injective.mem_set_image,mem_closedBall,mem_ball,dist_zero_right,b]
  exact ⟨le_rfl,lt_irrefl _⟩

end
end Tame.Brown

end
