module

public import Intrexagon.TubeOrient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S U : Set Space} {a b u t l r : ℝ}
  {I O A L P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {f g : R3 → R3} {x y : R3}
open WeakSakuma.Puncture

theorem choose_inside {X : Type} [TopologicalSpace X] {V U : Set X}
    (E : World ≃ₜ X) (q : Split (E '' equator) V U) :
    ∃ H : World ≃ₜ X, EqOn H E equator ∧ H '' base = V := by
  have h := (model (0:R3)).image E
  have b : E ↑(0:R3) ∈ E '' base :=
    mem_image_of_mem E (mem_image_of_mem OnePoint.some (mem_ball_self one_pos))
  rcases q.out (disjoint_left.mp h.miss b) with i|i
  · exact ⟨E,fun _ _ => rfl,(h.unique q ⟨_,b,i⟩).1⟩
  refine ⟨(involution (0:R3)).trans E,fun _ m => congrArg E (inversion_fixes _ m),?_⟩
  change (E ∘ involution (0:R3)) '' _ = _
  rw [image_comp,inversion_swaps]
  exact (h.unique q.swap ⟨_,b,i⟩).2

structure Fill (H : Space ≃ₜ R3) (F : R3 → Sphere) (L : Set Sphere) : Prop where
  full : Fit F box (closure L)
  inside : Fit F core L
  formulas : ∃ f, Form cube f ∧ EqOn F (place H ∘ f) cube

theorem fill (p : Param f M) (h : Split (place H '' M) I O) :
    ∃ F, Fill H F I ∧ EqOn F (place H ∘ f) cube := by
  obtain ⟨E,a⟩ := p.ball
  let J := E.symm.trans H.symm.onePointCongr
  have c (y : R3) (m : y ∈ cube) : J ↑y = place H (f y) :=
    congrArg H.symm.onePointCongr (E.symm_apply_eq.mpr (a y m).symm)
  have d : J '' equator = place H '' M := by
    rw [← p.eq,Banks.equator,rimAt,image_image,image_image]
    exact image_congr c
  obtain ⟨A,t,u⟩ := choose_inside J (show Split (J '' equator) I O from d.symm ▸ h)
  let F := A ∘ (OnePoint.some : R3 → World)
  have e : EqOn F (place H ∘ f) cube := fun y m =>
    (t (mem_image_of_mem _ m)).trans (c y m)
  have x := A.continuous.comp OnePoint.continuous_coe
  have y := A.injective.comp OnePoint.coe_injective
  have k : F '' box = closure I := by
    rw [← u,← A.image_closure,compact_ball _ zero_lt_one]
    exact image_comp _ _ _
  have l : F '' core = I := (image_comp _ _ _).trans u
  exact ⟨_,⟨k ▸ Fit.inclusion (x.continuousOn (s := box)) y.injOn,
    l ▸ Fit.inclusion (x.continuousOn (s := core)) y.injOn,⟨_,p.pl,e⟩⟩,e⟩

structure Twins (H : Space ≃ₜ R3) (F G : R3 → Sphere) (L O : Set Sphere)
    (d e : Plane → R3) (s : ℝ) : Prop where
  sign : |s| = 1
  first : Fill H F L
  second : Fill H G O
  start : ∀ z ∈ slab, F (1,z) = place H (d z) ∧ G (1,z) = place H (d z)
  finish : ∀ z ∈ slab, F (-1,z) = place H (e (mirror s z)) ∧ G (-1,z) = place H (e (mirror s z))
  meet : closure L ∩ closure O = pane H d ∪ pane H e

theorem Trim.twins (q : Trim K H S I O L P a b d e M) :
    ∃ F G s, Twins H F G L O d e s := by
  obtain ⟨s,f,g,j,p,u,l,r⟩ := q.params
  have h := q.small.split
  rw [reduced,placed] at h
  obtain ⟨F,Ft,Fq⟩ := fill u h
  obtain ⟨G,Gt,Gq⟩ := fill p (show Split (place H '' (H '' S)) O I from by
    rw [place_image]; exact q.old.split.swap)
  refine ⟨_,_,_,j,Ft,Gt,?_,?_,q.meet⟩
  · intro z m
    rw [Fq (top_mem m),Gq (top_mem m),comp_apply,comp_apply,(l z m).1,(l z m).2]
    exact ⟨rfl,rfl⟩
  intro z m
  have n : ((-1,z):R3) ∈ cube := by
    rw [cube_iff,Prod.norm_mk,Real.norm_eq_abs,abs_neg,abs_one,max_eq_left m]
  rw [Fq n,Gq n,comp_apply,comp_apply,(r z m).1,(r z m).2]
  exact ⟨rfl,rfl⟩

end
end Tame.Subdivision

end
