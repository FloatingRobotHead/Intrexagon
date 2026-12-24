module

public import Intrexagon.HorizontalLip
public import PlaneCellTree
public import PlanePrune

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

theorem second_coord {a : Z → ℝ} (c : Continuous a) {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (inc : ∀ x y : Z, x.1 = y.1 → x.2 < y.2 → x.2 + a x < y.2 + a y) :
    ∃ X : Z ≃ₜ Z, PL.Made X ∧ ∀ x, X x = (x.1,x.2 + a x) := by
  let T := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toHomeomorph
  have t : PL.Made T := (PL.linear (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).made
  obtain ⟨G,g,e⟩ := rising_product (c.comp T.continuous) (fun x => bd (T x))
    (fun x y same lt => inc (T x) (T y) same lt)
  refine ⟨(T.symm.trans G).trans T,(t.symm.trans g).trans t,?_⟩
  intro x
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,e,Function.comp_apply,Homeomorph.apply_symm_apply]
  rfl

theorem shift {w : Z → Z} (c : Continuous w)
    {M : ℝ} (bd : ∀ x, ‖w x‖ ≤ M)
    (lip : ∀ x y : Z, 2 * dist (w x) (w y) ≤ dist x y) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ ∀ x, H x = x + w x := by
  have b (x : Z) : |(w x).1| ≤ M ∧ |(w x).2| ≤ M := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using bd x
  obtain ⟨X,a,h⟩ := rising_product c.fst (fun x => (b x).1)
    (fun x y => (drift_pair (lip x y)).1)
  have step' (x y : Z) (q : x.1 = y.1) (lt : x.2 < y.2) :
      x.2 + (w (X.symm x)).2 < y.2 + (w (X.symm y)).2 := by
    obtain ⟨u,rfl⟩ := X.surjective x
    obtain ⟨v,rfl⟩ := X.surjective y
    rw [X.symm_apply_apply,X.symm_apply_apply]
    rw [h,h] at q lt ⊢
    exact (drift_pair (lip u v)).2 q lt
  obtain ⟨Y,d,k⟩ := second_coord (c.snd.comp X.symm.continuous)
    (fun x => (b (X.symm x)).2) step'
  refine ⟨X.trans Y,a.trans d,?_⟩
  intro x
  rw [Homeomorph.trans_apply,k,Function.comp_apply,X.symm_apply_apply,h]
  rfl

end
end Tame.Engulf

end
