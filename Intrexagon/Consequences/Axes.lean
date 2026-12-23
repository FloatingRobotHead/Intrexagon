module

public import Intrexagon.Consequences.Transport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- One core circle fixes exactly one sheet. The other fixes none. After transport
along the meridian, commuting would force the second to preserve the unique fixed sheet. -/
namespace IndependentWeave
open Set Real Path.Homotopic
open scoped unitInterval
noncomputable section
def Abel (Y : Type) [TopologicalSpace Y] :=
  ∀ (x : Y) (p q : Path x x), (p.trans q).Homotopic (q.trans p)

def axis (i : Bool) (a : ℝ) : X :=
  ⟨⟨if i then (0,5 * E a) else (5 * E a,0),by
    cases i <;> norm_num [norm_mul,unitE]⟩,by
    intro h
    have e := h.1
    cases i <;> norm_num [norm_mul,unitE] at e⟩
lemma legal (i : Bool) (a : ℝ) : valid (axis i a) i a := by
  constructor
  · left; cases i <;> norm_num [strong,coord,axis,norm_mul,unitE]
  cases i <;> norm_num [axis,dir,coord,norm_mul,unitE]

def circuit (i : Bool) (a : ℝ) : Path (axis i a) (axis i a) where
  toFun t := axis i (a+t)
  continuous_toFun := by cases i <;> unfold axis <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  source' := by simp
  target' := by
    have h : E 1 = 1 := by simpa using intE 1
    simp [axis,plusE,h]
lemma action (i : Bool) (a : ℝ) (v : Fin 3) :
    cov.monodromy (.mk (circuit i a)) (ink (axis i a) i a v) =
      ink (axis i a) i a ((step i)⁻¹ v) := by
  simpa using run (p:=circuit i a) (a:=fun t => a+t) (by fun_prop)
    (fun t => legal i _) (by simp) v

def meridian (t : I) : X :=
  let r := 5*(1-(t:ℝ))
  let s := √(25-r^2)
  have hr : 0 ≤ r := by unfold r; linarith [t.property.2]
  have hs : s^2 = 25-r^2 := Real.sq_sqrt (by
    have : r ≤ 5 := by unfold r; linarith [t.property.1]
    nlinarith)
  ⟨⟨(-↑r,↑s),by
    simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]; linarith⟩,by
    rintro ⟨h,e⟩
    change ‖(-(r:ℂ))‖ = 3 at h
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at h
    have sp : 0 ≤ s := Real.sqrt_nonneg _
    have k : s = 4 := by nlinarith
    change dir (-(r:ℂ)) ^ 3 = dir (s:ℂ) ^ 2 at e
    norm_num [dir,h,k] at e⟩

def bridge : Path (axis false (1/2)) (axis true 0) where
  toFun := meridian
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    change Continuous (fun t : I => (-(↑(5*(1-(t:ℝ))) : ℂ), (↑(√(25-(5*(1-(t:ℝ)))^2)) : ℂ)))
    fun_prop
  source' := by
    have h : E (1/2) = -1 := by
      unfold E; push_cast
      rw [show (1:ℂ)/2*(2*π*Complex.I) = ↑π * Complex.I by ring,Complex.exp_pi_mul_I]
    norm_num [meridian,axis,h]
  target' := by norm_num [meridian,axis,show √(25:ℝ) = 5 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]

theorem twisted : ¬ Abel X := by
  intro ab
  let p := circuit false (1/2)
  let q := circuit true 0
  let b := Path.Homotopic.Quotient.mk bridge
  let u := ink (axis false (1/2)) false (1/2)
  let v := ink (axis true 0) true 0
  let M := cov.monodromy (Path.Homotopic.Quotient.mk p)
  let N := cov.monodromy (Path.Homotopic.Quotient.mk q)
  have fix : ∀ e, M e = e ↔ e = u 0 := by
    intro e
    obtain ⟨k,rfl⟩ := u.surjective e
    change cov.monodromy (.mk (circuit false (1/2))) (ink _ false (1/2) k) = _ ↔ _
    rw [action,u.injective.eq_iff,u.injective.eq_iff]
    fin_cases k <;> decide
  have free : ∀ e, N e ≠ e := by
    intro e
    obtain ⟨k,rfl⟩ := v.surjective e
    change cov.monodromy (.mk (circuit true 0)) (ink _ true 0 k) ≠ _
    rw [action,ne_eq,v.injective.eq_iff]
    fin_cases k <;> decide
  have eq := Path.Homotopic.Quotient.eq.mpr (ab _ p ((bridge.trans q).trans bridge.symm))
  have h := congrArg (fun z => cov.monodromy z (u 0)) eq
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,IsCoveringMap.monodromy_trans_apply] at h
  change cov.monodromy b.symm (N (cov.monodromy b (M (u 0)))) =
    M (cov.monodromy b.symm (N (cov.monodromy b (u 0)))) at h
  rw [(fix _).mpr rfl] at h
  apply free (cov.monodromy b (u 0))
  apply (cov.monodromy_bijective b.symm).1
  rw [(fix _).mp h.symm,← cov.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,cov.monodromy_refl]
  rfl

end
