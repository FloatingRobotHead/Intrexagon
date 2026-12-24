module

public import Intrexagon.MatchCircle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a u l : ℝ} {e : Plane → R3} {h j : Sphere → Sphere} {x y : R3}
open Tame.Cut
attribute [local instance] Double.metric
open WeakSakuma.Puncture

abbrev incl : R3 → World := OnePoint.some
abbrev flip : World ≃ₜ World := involution 0

theorem flip_twice (x) : flip (flip x) = x := swap_twice _ _

theorem flip_line : MapsTo flip line line := by
  rintro _ (rfl | ⟨s,rfl⟩)
  · exact Or.inr ⟨0,rfl⟩
  change Puncture.swap (0:R3) (ax s) ∈ line
  by_cases h : ax s = 0
  · rw [h,swap_self]
    exact Or.inl rfl
  rw [swap_of_ne h,invAt,sub_zero,add_zero]
  refine Or.inr ⟨(dist (ax s) 0)⁻¹ ^ 2 * s,congrArg OnePoint.some ?_⟩
  simp [ax,Prod.smul_mk]

theorem line_part : line ∩ closure base = incl '' axis := by
  rw [base,compact_ball _ zero_lt_one]
  apply Subset.antisymm
  · rintro _ ⟨l,x,m,rfl⟩
    rcases l with h|⟨s,h⟩
    · exact (OnePoint.coe_ne_infty _ h).elim
    have e := OnePoint.coe_injective h
    subst x
    exact ⟨_,⟨s,(box_iff.mp m).1,rfl⟩,rfl⟩
  rintro _ ⟨x,m,rfl⟩
  refine ⟨?_,x,axis_sub m,rfl⟩
  obtain ⟨s,_,rfl⟩ := m
  exact Or.inr ⟨s,rfl⟩

theorem flipped : flip '' closure base = closure (farAt (0:R3) 1) := by
  rw [flip,base,Homeomorph.image_closure,inversion_swaps]

theorem whole_line : incl '' axis ∪ flip '' (incl '' axis) = line := by
  rw [← line_part]
  apply Subset.antisymm
  · exact union_subset inter_subset_left (flip_line.mono_left inter_subset_left).image_subset
  intro x m
  rcases (model (0:R3)).full.symm.subset (mem_univ x) with i|i
  · exact Or.inl ⟨m,i⟩
  obtain ⟨y,j,rfl⟩ := flipped.symm.subset i
  exact Or.inr ⟨y,⟨flip_twice y ▸ flip_line m,j⟩,rfl⟩

abbrev firstModel := unwrap ∘ incl
abbrev lastModel := unwrap ∘ flip ∘ incl ∘ rev

theorem first_model : Model firstModel := Fit.inclusion
  (unwrap.continuous.comp OnePoint.continuous_coe).continuousOn
  (unwrap.injective.comp OnePoint.coe_injective).injOn

theorem last_model : Model lastModel := Fit.inclusion
  (unwrap.continuous.comp (flip.continuous.comp (OnePoint.continuous_coe.comp rev_cont))).continuousOn
  (unwrap.injective.comp (flip.injective.comp
    (OnePoint.coe_injective.comp (show Involutive rev from rev_rev).injective))).injOn

theorem first_box : firstModel '' box = unwrap '' closure base := by
  rw [firstModel,image_comp,base,compact_ball _ zero_lt_one]

theorem last_box : lastModel '' box = unwrap '' closure (farAt (0:R3) 1) := by
  rw [lastModel,image_comp,image_comp,image_comp,rev_box.image,← flipped,base,
    compact_ball _ zero_lt_one]

theorem models_cover : firstModel '' box ∪ lastModel '' box = univ := by
  rw [first_box,last_box,← image_union,(model (0:R3)).full,image_univ,unwrap.surjective.range_eq]

theorem models_meet : firstModel '' box ∩ lastModel '' box = firstModel '' cube := by
  rw [first_box,last_box,← image_inter unwrap.injective,(model (0:R3)).inter,
    firstModel,image_comp]

theorem models_seam : lastModel '' cube = firstModel '' cube := by
  rw [lastModel,image_comp,image_comp,image_comp,rev_cube.image,firstModel,image_comp,
    show incl '' cube = rimAt (0:R3) 1 from rfl,flip,(inversion_fixes _).image_eq,image_id]

theorem models_marked : firstModel '' axis ∪ lastModel '' axis = Double.circle := by
  rw [firstModel,lastModel,image_comp,image_comp,image_comp,image_comp,rev_axis,
    ← image_union,whole_line,line_round]

theorem last_end : lastModel (ax (-1)) = firstModel (ax 1) := by
  have u : rev (ax (-1)) = ax 1 := by simp [rev,ax]
  rw [lastModel,comp_apply,comp_apply,comp_apply,u]
  exact congrArg unwrap (inversion_fixes (0:R3) (mem_image_of_mem _ plus))

theorem first_end : lastModel (ax 1) = firstModel (ax (-1)) :=
  congrArg unwrap (inversion_fixes (0:R3) (mem_image_of_mem _ minus))

end
end Tame.Matching

end
