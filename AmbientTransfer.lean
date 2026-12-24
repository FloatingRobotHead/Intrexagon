module

public import Tame.Affine
public import Ambient
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set
open WeakSakuma (R3)
noncomputable section

def toR3L : Space ≃L[ℝ] R3 where
  toFun p := (p 0,p 1,p 2)
  invFun p := !₂[p.1,p.2.1,p.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

abbrev toR3 := toR3L.toHomeomorph

theorem toR3_round : toR3 '' roundCircle = WeakSakuma.roundCircle := by
  rw [roundCircle,← range_comp]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨Real.cos_sq_add_sin_sq t,rfl⟩
  intro hx
  obtain ⟨n,h⟩ := WeakSakuma.Ambient.is_round.mp hx
  let z : ℂ := ⟨x.1,x.2.1⟩
  have nz : ‖z‖ = 1 := n
  have c := Complex.norm_mul_cos_arg z
  have s := Complex.norm_mul_sin_arg z
  rw [nz,one_mul] at c s
  exact ⟨z.arg,Prod.ext c (Prod.ext s h.symm)⟩

def PreservesRound (H : Space ≃ₜ Space) : Prop := IsUnknot (H '' roundCircle)

namespace PreservesRound
variable {H J : Space ≃ₜ Space} {S : Set Space}

theorem push (he : PreservesRound H) (h : IsUnknot S) : IsUnknot (H '' S) :=
  (AmbientIsotopic.conjugate h H).trans he

theorem comp (he : PreservesRound H) (hj : PreservesRound J) : PreservesRound (H.trans J) := by
  have h := hj.push he
  rw [image_image] at h
  exact h

theorem symm (he : PreservesRound H) : PreservesRound H.symm := by
  have h := (AmbientIsotopic.conjugate he H.symm).symm
  rw [image_image,show (fun x => H.symm (H x)) = id from funext H.symm_apply_apply,
    image_id] at h
  exact h

theorem pullback (he : PreservesRound H) (h : IsUnknot (H '' S)) : IsUnknot S := by
  have h' := he.symm.push h
  rw [image_image,show (fun x => H.symm (H x)) = id from funext H.symm_apply_apply,
    image_id] at h'
  exact h'

end PreservesRound
end
end Tame

end
