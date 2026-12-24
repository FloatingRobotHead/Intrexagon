module

public import Intrexagon.CoatFull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
open WeakSakuma Brown
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def vertical (d : P → ℝ) (c : Continuous d) (p : ∀ y, 0 < d y) :
    (ℝ × P) ≃ₜ (ℝ × P) where
  toFun x := (x.1/d x.2,x.2)
  invFun x := (x.1*d x.2,x.2)
  left_inv x := Prod.ext (div_mul_cancel₀ _ (p _).ne') rfl
  right_inv x := Prod.ext (mul_div_cancel_right₀ _ (p _).ne') rfl
  continuous_toFun :=
    (continuous_fst.div (c.comp continuous_snd) fun x => (p x.2).ne').prodMk continuous_snd
  continuous_invFun := by fun_prop

def horizontal (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    (ℝ × P) ≃ₜ (ℝ × P) where
  toFun x := (x.1,max 1 x.1 • x.2)
  invFun x := (x.1,(max 1 x.1)⁻¹ • x.2)
  left_inv x := Prod.ext rfl (inv_smul_smul₀
    (ne_of_gt (lt_max_of_lt_left (zero_lt_one : (0:ℝ) < 1))) _)
  right_inv x := Prod.ext rfl (smul_inv_smul₀
    (ne_of_gt (lt_max_of_lt_left (zero_lt_one : (0:ℝ) < 1))) _)
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_fst.prodMk
    (((continuous_const.max continuous_fst).inv₀
      fun _ => ne_of_gt (lt_max_of_lt_left zero_lt_one)).smul continuous_snd)

theorem to_radial {d : P → ℝ} (c : Continuous d) (p : ∀ y, 0 < d y) :
    ∃ H : (ℝ × P) ≃ₜ (ℝ × P), ∀ (t : ℝ) (y : P), 1 ≤ 2*t → 1/2 ≤ 2*(1-t) →
      H ((2*t-1)*d y,y) = radius t • ((1:ℝ),y) := by
  refine ⟨((vertical d c p).trans ((Homeomorph.addRight (1:ℝ)).prodCongr (Homeomorph.refl _))).trans
    (horizontal P),?_⟩
  intro t y u v
  change ((2*t-1)*d y/d y+1,max 1 ((2*t-1)*d y/d y+1) • y) =
    (radius t * 1,radius t • y)
  rw [mul_div_cancel_right₀ _ (p y).ne',sub_add_cancel,radius_linear v,max_eq_right u,mul_one]

end
end Tame.Coat

end
