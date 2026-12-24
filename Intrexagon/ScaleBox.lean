module

public import Intrexagon.Sections
public import Intrexagon.Passage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Metric Turn
noncomputable section

def WholeBefore (k : ℝ → Strip) (P Q : Set ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ Q, (k i).2 = (k j).2 → (k i).1 ≤ (k j).1

structure ScaleBox (F : Strip ≃ₜ Strip) (x : Strip) (s r : ℝ) : Prop where
  pos : 0 < s
  rad : 0 < r
  appr : PL.Made F
  form : ∀ y, F y = ((y.1 - x.1) / s,r⁻¹ • (y.2 - x.2))

theorem scale_box (x : Strip) {s r : ℝ} (p : 0 < s) (q : 0 < r) :
    ∃ F : Strip ≃ₜ Strip, ScaleBox F x s r := by
  obtain ⟨V,hv,v⟩ := fiber_map (fun _ => s⁻¹) (fun _ => -(x.1/s)) continuous_const
    continuous_const (fun _ => inv_pos.mpr p)
  obtain ⟨W,hw,w⟩ := sections (fun _ => r⁻¹) (fun _ => -(r⁻¹ • x.2)) continuous_const
    continuous_const (fun _ => inv_pos.mpr q)
  refine ⟨V.trans W,p,q,hv.trans hw,fun y => ?_⟩
  rw [Homeomorph.trans_apply,w,v]
  apply Prod.ext
  · change s⁻¹ * y.1 + -(x.1/s) = (y.1-x.1)/s
    rw [sub_div,div_eq_inv_mul y.1,sub_eq_add_neg]
  change r⁻¹ • y.2 + -(r⁻¹ • x.2) = r⁻¹ • (y.2 - x.2)
  rw [smul_sub,sub_eq_add_neg]

namespace ScaleBox
variable {F : Strip ≃ₜ Strip} {x y : Strip} {s r : ℝ}

theorem zero (w : ScaleBox F x s r) : F x = 0 := by
  rw [w.form,sub_self,sub_self,zero_div,smul_zero]
  rfl

theorem vertical (w : ScaleBox F x s r) :
    |(F y).1| < 1 ↔ dist y.1 x.1 < s := by
  rw [w.form,Real.dist_eq]
  change |(y.1-x.1)/s| < 1 ↔ _
  rw [abs_div,abs_of_pos w.pos,div_lt_iff₀ w.pos,one_mul]

theorem inside (w : ScaleBox F x s r) :
    ‖F y‖ < 1 ↔ dist y.1 x.1 < s ∧ dist y.2 x.2 < r := by
  rw [box_open,w.vertical,w.form,dist_eq_norm_sub y.2]
  change _ ∧ ‖r⁻¹ • (y.2-x.2)‖ < 1 ↔ _
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr w.rad).le,
    inv_mul_lt_iff₀ w.rad,mul_one]

theorem closed (w : ScaleBox F x s r) :
    ‖F y‖ ≤ 1 ↔ dist y.1 x.1 ≤ s ∧ dist y.2 x.2 ≤ r := by
  rw [box_closed,disk_mem,w.form,Real.dist_eq,dist_eq_norm_sub y.2]
  change |(y.1-x.1)/s| ≤ 1 ∧ ‖r⁻¹ • (y.2-x.2)‖ ≤ 1 ↔ _
  rw [abs_div,abs_of_pos w.pos,div_le_iff₀ w.pos,one_mul,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr w.rad).le,inv_mul_le_iff₀ w.rad,mul_one]

theorem before (w : ScaleBox F x s r) {k : ℝ → Strip} {P Q : Set ℝ}
    (h : WholeBefore k P Q) : Before (F ∘ k) P Q := by
  intro i hi j hj _ _ eq
  rw [Function.comp_apply,w.form,Function.comp_apply,w.form] at eq ⊢
  change r⁻¹ • ((k i).2-x.2) = r⁻¹ • ((k j).2-x.2) at eq
  have e := sub_left_inj.mp (smul_right_injective Z (inv_ne_zero w.rad.ne') eq)
  exact div_le_div_of_nonneg_right (sub_le_sub (h _ hi _ hj e) (le_refl x.1)) w.pos.le

end ScaleBox
end
end Tame.Stack

end
