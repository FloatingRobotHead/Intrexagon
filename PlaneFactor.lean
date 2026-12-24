module

public import PhaseEdges
public import PlaneFiniteApprox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set WeakSakuma PhaseEdges
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1 : ℝ)

private theorem arg_angleMap (x : 𝕋) : arg (angleMap x : ℂ) = x := by
  rw [arg,dif_pos (angleMap x).coe_ne_zero,Homeomorph.symm_apply_eq]
  apply Circle.ext
  change ‖(angleMap x : ℂ)‖⁻¹ • (angleMap x : ℂ) = (angleMap x : ℂ)
  rw [Circle.norm_coe,inv_one,one_smul]

private theorem correct_argument {X : Type} [TopologicalSpace X]
    (f : C(X,𝕋)) (F : X → ℂ) (cf : Continuous F)
    (near : ∀ x, dist (F x) (angleMap (f x) : ℂ) < 1) :
    (∀ x, F x ≠ 0) ∧ ∃ g : C(X,ℝ), ∀ x, f x = (g x : 𝕋) + arg (F x) := by
  let u (x : X) := (angleMap (f x) : ℂ)
  let S (p : unitInterval × X) := u p.2 + (1-p.1.val) • (F p.2 - u p.2)
  have cs : Continuous S := by
    have c := angleMap.continuous.subtype_val.comp (f.continuous.comp
      (continuous_snd (X := unitInterval)))
    exact c.add ((continuous_const.sub continuous_fst.subtype_val).smul
      ((cf.comp continuous_snd).sub c))
  have nz (p : unitInterval × X) : S p ≠ 0 := by
    intro eq
    have h : dist (S p) (u p.2) < 1 := (segment_near _ _ p.1).trans_lt (near p.2)
    rw [eq,dist_zero_left,show ‖u p.2‖ = 1 from Circle.norm_coe _] at h
    exact (lt_irrefl _ h)
  have nf (x : X) : F x ≠ 0 := by simpa [S] using nz (0,x)
  let H : C(unitInterval × X,𝕋) := ⟨fun p => arg (S p) - arg (F p.2),
    (arg_cont cs nz).sub ((arg_cont cf nf).comp continuous_snd)⟩
  let z := ContinuousMap.const X (0:ℝ)
  have zero (x : X) : H (0,x) = (z x : 𝕋) := by
    change arg (S (0,x)) - arg (F x) = ((0:ℝ) : 𝕋)
    simp [S]
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let G := cov.liftHomotopy H z zero
  refine ⟨nf,⟨fun x => G (1,x),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  intro x
  have e : (G (1,x) : 𝕋) = arg (S (1,x)) - arg (F x) :=
    congrFun (cov.liftHomotopy_lifts H z zero) (1,x)
  change f x = (G (1,x) : 𝕋) + arg (F x)
  simp [e,S,u,arg_angleMap]

theorem plane_factor {K : Set P} (cp : IsCompact K) (f : C(↥K,𝕋)) :
    ∃ F : P → ℂ, Continuous F ∧ {x | F x = 0}.Finite ∧
      (∀ x : K, F x ≠ 0) ∧ ∃ g : C(↥K,ℝ), ∀ x : K, f x = (g x : 𝕋) + arg (F x) := by
  let h : C(↥K,ℂ) := ⟨fun x => (angleMap (f x) : ℂ),
    angleMap.continuous.subtype_val.comp f.continuous⟩
  have dim : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  let : FiniteDimensional ℝ ℂ := FiniteDimensional.of_finrank_pos (by rw [dim]; decide)
  obtain ⟨F,c,fin,_,ap⟩ := plane_finite_approx dim.ge cp h zero_lt_one
  exact ⟨F,c,fin,correct_argument f (fun x => F x.val) (c.comp continuous_subtype_val) ap⟩

end
end Tame

end
