module

public import PairSpace
public import Foundations

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PairArc
open Set
noncomputable section

private theorem open_angle (g : Ioo (-1:ℝ) 1 → Circle) (cg : Continuous g) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioo (-1:ℝ) 1) ∧
      ∀ x : Ioo (-1:ℝ) 1, Circle.exp (r x) = g x := by
  let S := Ioo (-1:ℝ) 1
  have : ContractibleSpace S :=
    (convex_Ioo (-1:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  obtain ⟨a,c,e⟩ := WeakSakuma.Tower.contractible_lift Circle.isCoveringMap_exp
    Circle.exp_surjective g cg
  let r (t : ℝ) := if ht : t ∈ S then a ⟨t,ht⟩ else 0
  have h (t : S) : r t = a t := dif_pos t.property
  refine ⟨r,continuousOn_iff_continuous_restrict.mpr ?_,fun t => (congrArg Circle.exp (h t)).trans (e t)⟩
  rwa [show S.domRestrict r = a from funext h]

theorem phase (f : ℝ → ℂ) (cf : Continuous f) (nz : ∀ t, f t ≠ 0 ↔ t ∈ Ioo (-1:ℝ) 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioo (-1:ℝ) 1) ∧
      ∀ t, Complex.exp ((θ t : ℂ)*Complex.I) * f t = (‖f t‖ : ℂ) := by
  let S := Ioo (-1:ℝ) 1
  let v (t : S) : ℂ := (‖f t‖ : ℂ) / f t
  have nv (t : S) : f t ≠ 0 := (nz t).mpr t.property
  have mag (t : S) : ‖v t‖ = 1 := by
    rw [show v t = _ / f t from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (nv t))]
  let g (t : S) : Circle := ⟨v t,mem_sphere_zero_iff_norm.mpr (mag t)⟩
  have cv : Continuous v :=
    (Complex.continuous_ofReal.comp (cf.comp continuous_subtype_val).norm).div
      (cf.comp continuous_subtype_val) nv
  have cg : Continuous g := cv.subtype_mk _
  obtain ⟨θ,cθ,eq⟩ := open_angle g cg
  refine ⟨θ,cθ,fun t => ?_⟩
  by_cases ht : t ∈ S
  · have e := congrArg (fun z : Circle => (z : ℂ)) (eq ⟨t,ht⟩)
    change Complex.exp ((θ t : ℂ)*Complex.I) = (‖f t‖ : ℂ) / f t at e
    rw [e,div_mul_cancel₀ _ ((nz t).mpr ht)]
  have zero := not_ne_iff.mp (mt (nz t).mp ht)
  simp [zero]

end
end Tame.PairArc

end
