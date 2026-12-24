module

public import Intrexagon.Made
public import Intrexagon.Turn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open PL Turn Function
noncomputable section

def roll : Strip ≃L[ℝ] Strip :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.2.1,p.2.2,p.1)
      invFun := fun p => (p.2.2,p.1,p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem fiber_map (a b : Z → ℝ) (ca : Continuous a) (cb : Continuous b)
    (pos : ∀ u, 0 < a u) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ ∀ p, H p = (a p.2 * p.1 + b p.2,p.2) := by
  exact ⟨_,(Rising.rising_fiberChange a b ca cb pos).made,fun _ => rfl⟩

theorem sections (a : ℝ → ℝ) (b : ℝ → Z) (ca : Continuous a) (cb : Continuous b)
    (pos : ∀ u, 0 < a u) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ ∀ p, H p = (p.1,a p.1 • p.2 + b p.1) := by
  obtain ⟨X,hx,x⟩ := fiber_map (fun v => a v.2) (fun v => (b v.2).1)
    (ca.comp continuous_snd) (cb.fst.comp continuous_snd) (fun v => pos v.2)
  obtain ⟨Y,hy,y⟩ := fiber_map (fun v => a v.1) (fun v => (b v.1).2)
    (ca.comp continuous_fst) (cb.snd.comp continuous_fst) (fun v => pos v.1)
  let R := roll.toHomeomorph
  have r : Made R := (PL.linear roll).made
  refine ⟨(((R.trans X).trans R).trans Y).trans R,
    (((r.trans hx).trans r).trans hy).trans r,?_⟩
  intro p
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Homeomorph.trans_apply,
    Homeomorph.trans_apply,x,y]
  rfl

theorem translate (b : ℝ → Z) (cb : Continuous b) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ ∀ p, H p = (p.1,p.2 + b p.1) := by
  obtain ⟨H,h,e⟩ := sections (fun _ => 1) b continuous_const cb (fun _ => zero_lt_one)
  exact ⟨H,h,fun p => by simpa using e p⟩

end
end Tame.Stack

end
