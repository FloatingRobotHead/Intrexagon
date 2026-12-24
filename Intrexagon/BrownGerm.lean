module

public import Intrexagon.BrownCompact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {a b : Y}

theorem DoubleMap.change {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (d : DoubleMap f a b) (e : U ≃ₜ X) (h : Y ≃ₜ V) :
    DoubleMap (h ∘ f ∘ e) (h a) (h b) :=
  ⟨h.continuous.comp (d.cont.comp e.continuous),h.surjective.comp (d.onto.comp e.surjective),
   fun z u v x y l r => e.injective <| d.single (h.symm z)
      (mt h.symm_apply_eq.mp u) (mt h.symm_apply_eq.mp v) _ _
        (h.eq_symm_apply.mpr l) (h.eq_symm_apply.mpr r)⟩

theorem Resolved.change {q : X → Y} {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (d : Resolved q f a) (e : U ≃ₜ X) (h : Y ≃ₜ V) :
    Resolved (h ∘ q ∘ e) (h ∘ f ∘ e) (h a) := by
  refine ⟨h.continuous.comp (d.cont.comp e.continuous),
    h.surjective.comp (d.onto.comp e.surjective),
    fun z u x y l r => e.injective <| d.single (h.symm z)
      (mt h.symm_apply_eq.mp u) _ _ (h.eq_symm_apply.mpr l) (h.eq_symm_apply.mpr r),?_⟩
  have t : Tendsto h.symm (𝓝 (h a)) (𝓝 a) := by
    simpa only [Homeomorph.symm_apply_apply] using h.symm.continuous.tendsto (h a)
  filter_upwards [t.eventually d.near] with y l x
  simp only [comp_apply,← h.eq_symm_apply,l (e x)]

theorem DoubleMap.resolve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (dim : 1 < Module.finrank ℝ V) (n : a ≠ b)
    (m : DoubleMap f a b) (e : OnePoint V ≃ₜ X) (h : Y ≃ₜ OnePoint V)
    (u : h a ≠ ∞) (v : h b ≠ ∞) (g : ∀ᶠ x in 𝓝 ∞, h (f (e x)) = x) :
    ∃ q, Resolved q f a := by
  obtain ⟨A,i⟩ := OnePoint.ne_infty_iff_exists.mp u
  obtain ⟨B,j⟩ := OnePoint.ne_infty_iff_exists.mp v
  have diff : A ≠ B := fun l => n (h.injective (i.symm.trans ((congrArg OnePoint.some l).trans j)))
  have p := m.change e h
  rw [← i,← j] at p
  obtain ⟨q,r⟩ := p.affine g dim diff
  rw [i] at r
  have b := r.change e.symm h.symm
  have z : h.symm ∘ (h ∘ f ∘ e) ∘ e.symm = f := by ext x; simp
  rw [z,h.symm_apply_apply] at b
  exact ⟨_,b⟩

end
end Tame.Brown

end
