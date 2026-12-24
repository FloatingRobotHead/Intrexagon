module

public import Intrexagon.AngularRigidity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i k x y z u v s : ℝ} {F : Set ℝ} {A : Pt}
  {C : Set Pt}
open Graph
namespace Axis
variable {F : Axis} {X Y : Pt} {σ : ℝ}

def frame (F : Axis) (X : Pt) : Pt := ((shear F.a F.b X).1,F.σ*(shear F.a F.b X).2)

theorem frame_inj (F : Axis) : Function.Injective F.frame := by
  intro X Y e
  apply (undo F.a F.nz).injective
  have a := congrArg Prod.fst e
  exact Prod.ext a (mul_left_cancel₀ F.sign (congrArg Prod.snd e))

theorem frame_ct (F : Axis) : Continuous F.frame :=
  (cont_shear _ _).fst.prodMk ((cont_shear _ _).snd.const_mul _)

theorem frame_proj (F : Axis) (A X : Pt) (α : ℝ) :
    F.frame (A+α • (X-A)) = F.frame A + α • (F.frame X-F.frame A) := by
  simp only [frame,shear_eq,map_add,map_smul,map_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  rw [mul_add,mul_left_comm F.σ,mul_sub F.σ]
  rfl

theorem down (F : Axis) (e : F.gap X ≤ 0) :
    (F.frame X).2 ≤ F.σ * F.g (F.frame X).1 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg F.σ) e
  rw [gap,pow_two,mul_assoc,mul_div_cancel₀ _ F.sign] at h
  rw [mul_sub,sub_nonpos] at h
  exact h

theorem up' (F : Axis) (e : 0 ≤ F.gap X) :
    F.σ * F.g (F.frame X).1 ≤ (F.frame X).2 := by
  have h := mul_nonneg (sq_nonneg F.σ) e
  rw [gap,pow_two,mul_assoc,mul_div_cancel₀ _ F.sign] at h
  rw [mul_sub,sub_nonneg] at h
  exact h

def Lower (F : Axis) (X Y : Pt) :=
  (F.frame X).1 = (F.frame Y).1 ∧ (F.frame X).2 ≤ (F.frame Y).2

theorem Shows.rigid (h : F.Shows C A) (m : A ∈ C) (g : F.Curved A) :
    ∀ᶠ Y in 𝓝 A, 0 ≤ F.gap Y → ∀ X, F.gap X ≤ 0 → ∀ α β : ℝ, α < β → β < 0 →
      F.Lower (A + α • (X-A)) (A + β • (Y-A)) → X = A := by
  obtain ⟨u,v,a,d⟩ := g
  have b := (F.gap_zero A).mpr ((GraphAt.graph h).self_of_nhdsWithin m)
  filter_upwards [F.frame_ct.fst.continuousAt.eventually (Ioo_mem_nhds a.1 a.2)]
    with Y y e X x α β l k s
  have t : (fun z => F.σ * F.g z) (F.frame A).1 = (F.frame A).2 :=
    le_antisymm (F.up' b.ge) (F.down b.le)
  simp only [Lower,frame_proj,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_sub,Prod.snd_sub,add_le_add_iff_left,add_right_inj] at s
  exact F.frame_inj (strict_scale d a y t (F.down x) (F.up' e) l k s.1 s.2)

theorem PlacedOn.above (h : F.PlacedOn J K t p i 1)
    (f : front J K p i) (a : alt J K p t < alt J K p i) (n : depth J K t p < 0) :
    ∀ᶠ x in 𝓝 i, 0 ≤ F.gap (proj J K t x) := by
  have ht := (factor_cont tendsto_const_nhds tendsto_id f t).eventually
    (gt_mem_nhds (factor_negative n f a))
  filter_upwards [h,ht] with x d e
  rw [proj_look,one_mul] at d
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero F.sign)
  rw [gap,pow_two,mul_assoc,mul_div_cancel₀ _ F.sign]
  apply nonneg_of_mul_nonpos_right _ (show factor J K t p x < 0 from e)
  change F.σ*factor J K t p x*_ ≤ 0 at d
  rw [mul_left_comm,← mul_assoc]
  exact d

end Axis
end
end Tame.Angle

end
