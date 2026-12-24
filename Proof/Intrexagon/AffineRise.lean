module

public import Intrexagon.Rising
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL.Rising
open Set Function
noncomputable section
variable {V : Type*} [NormedAddCommGroup V]

section
variable (a b : V → ℝ) (ca : Continuous a) (cb : Continuous b) (pos : ∀ u, 0 < a u)

def fiberChange : (ℝ × V) ≃ₜ (ℝ × V) where
  toFun x := (a x.2 * x.1 + b x.2, x.2)
  invFun x := ((a x.2)⁻¹ * (x.1 - b x.2), x.2)
  left_inv x := by simp [inv_mul_cancel_left₀ (pos _).ne']
  right_inv x := by simp [mul_inv_cancel_left₀ (pos _).ne']
  continuous_toFun := (((ca.comp continuous_snd).mul continuous_fst).add
    (cb.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (((ca.comp continuous_snd).inv₀ (fun p => (pos _).ne')).mul
    (continuous_fst.sub (cb.comp continuous_snd))).prodMk continuous_snd

theorem rising_fiberChange : Rising (fiberChange a b ca cb pos) := by
  refine ⟨fun _ => rfl,?_⟩
  intro x y eq lt
  change a x.2 * x.1 + b x.2 < a y.2 * y.1 + b y.2
  rw [eq]
  exact add_lt_add_left (mul_lt_mul_of_pos_left lt (pos _)) _

end

variable [NormedSpace ℝ V]

theorem fit (a b : ℝ) (ha : 0 < a) (l : V →L[ℝ] ℝ) :
    ∃ F : (ℝ × V) ≃ₜ (ℝ × V), Rising F ∧ Both F ∧
      ∀ x, (F x).1 = a*x.1 + l x.2 + b := by
  have f := rising_fiberChange (fun _ => a) (fun v => l v + b)
    continuous_const (l.continuous.add continuous_const) (fun _ => ha)
  let z := (LinearMap.fst ℝ ℝ V).toAffineMap
  let u := (LinearMap.snd ℝ ℝ V).toAffineMap
  let w := l.toLinearMap.toAffineMap.comp u
  let c := AffineMap.const ℝ (ℝ × V) b
  exact ⟨_,f,⟨Pieces.single ((a • z + (w + c)).prod u),
    Pieces.single ((a⁻¹ • (z - (w + c))).prod u)⟩,fun _ => (add_assoc _ _ _).symm⟩

theorem interpolate {H : (ℝ × V) ≃ₜ (ℝ × V)} (h : Rising H) (x y : ℝ × V) :
    ∃ F : (ℝ × V) ≃ₜ (ℝ × V), Rising F ∧ Both F ∧ F x = H x ∧ F y = H y := by
  suffices ∃ (a : ℝ) (l : V →L[ℝ] ℝ), 0 < a ∧
      a * (x.1-y.1) + l (x.2-y.2) = (H x).1 - (H y).1 by
    obtain ⟨a,l,pos,eq⟩ := this
    obtain ⟨F,f,p,e⟩ := fit a ((H y).1-a*y.1-l y.2) pos l
    rw [map_sub,mul_sub] at eq
    exact ⟨F,f,p,Prod.ext (by rw [e]; linarith) ((f.base x).trans (h.base x).symm),
      Prod.ext (by rw [e]; linarith) ((f.base y).trans (h.base y).symm)⟩
  by_cases same : x.2 = y.2
  · rcases lt_trichotomy x.1 y.1 with e|e|e
    · refine ⟨((H x).1-(H y).1)/(x.1-y.1),0,div_pos_of_neg_of_neg
        (sub_neg.mpr (h.lt x y same e)) (sub_neg.mpr e),?_⟩
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr e.ne), map_sub, same, sub_self,add_zero]
    · have eq : x = y := Prod.ext e same
      exact ⟨1,0,zero_lt_one,by simp [eq]⟩
    · refine ⟨((H x).1-(H y).1)/(x.1-y.1),0,
        div_pos (sub_pos.mpr (h.lt y x same.symm e)) (sub_pos.mpr e),?_⟩
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr e.ne'), map_sub, same, sub_self,add_zero]
  obtain ⟨L,w⟩ := SeparatingDual.exists_eq_one (R := ℝ) (sub_ne_zero.mpr same)
  refine ⟨1,((H x).1 - (H y).1 - (x.1-y.1)) • L,one_pos,?_⟩
  rw [smul_apply,w,smul_eq_mul,mul_one,one_mul,add_sub_cancel]

end
end Tame.PL.Rising

end
