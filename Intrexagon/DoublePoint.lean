module

public import Intrexagon.MatchCircle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Set Function Topology Filter Metric WeakSakuma Poly Double
open scoped OnePoint
noncomputable section
open WeakSakuma.Puncture

private theorem transverse {w : Plane} (n : w ≠ 0) :
    ∃ B : Plane ≃ₜ Plane, B 0 = 0 ∧ B w = (1/2,0) := by
  let e := Complex.equivRealProdCLM
  let z := e.symm w
  have h : z ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr n
  let a : ℂ := 1 / 2 / z
  let B := e.symm.toHomeomorph.trans ((Homeomorph.mulLeft₀ a (div_ne_zero (by norm_num) h)).trans
    e.toHomeomorph)
  refine ⟨B,?_,?_⟩
  · change e (a * e.symm 0) = 0
    simp
  change e (1 / 2 / z * z) = _
  rw [div_mul_cancel₀ _ h]
  ext <;> norm_num [e,Complex.equivRealProdCLM_apply]

theorem reset_axis {y : World} (off : y ∉ line) :
    ∃ A : R3 ≃ₜ R3, A.onePointCongr '' line = line ∧ unwrap (A.onePointCongr y) = ∞ ∧
      ∀ᶠ u in 𝓝 (ax 1), u ∈ cube → (A u).1 = 0 := by
  obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp
    (show y ≠ ∞ from fun e => off (Or.inl e))
  obtain ⟨B,b,e⟩ := transverse (show w.2 ≠ 0 from fun h =>
    off (Or.inr ⟨w.1,congrArg OnePoint.some (Prod.ext rfl h.symm)⟩))
  let f (v : Plane) := 1 + (w.1 - 1) * max 0 (4 * v.1 - 1)
  have c : Continuous f := by unfold f; fun_prop
  let A : R3 ≃ₜ R3 :=
    { toFun := fun x => (x.1 - f (B x.2),B x.2)
      invFun := fun x => (x.1 + f x.2,B.symm x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have t (s : ℝ) : A.onePointCongr (ax s) = (↑(ax (s-1)) : World) := by
    change (↑(A (ax s)) : World) = _
    simp [A,ax,b,f]
  refine ⟨A,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨_,rfl|⟨s,rfl⟩,rfl⟩
      · exact Or.inl rfl
      exact Or.inr ⟨_,(t s).symm⟩
    rintro _ (rfl|⟨s,rfl⟩)
    · exact ⟨_,Or.inl rfl,rfl⟩
    exact ⟨_,Or.inr ⟨s+1,rfl⟩,by rw [t,add_sub_cancel_right]⟩
  · have p : A w = (0,1/2,0) := by
      change (w.1 - f (B w.2),B w.2) = _
      rw [e]
      norm_num [f]
    change Puncture.swap north (toR3.symm (A w + (0,1/2,0))) = ∞
    rw [p,show toR3.symm ((0,1/2,0) + (0,1/2,0)) = north by
      apply toR3.injective; rw [toR3.apply_symm_apply]; norm_num; rfl]
    exact swap_self _
  have small : ∀ᶠ x in 𝓝 (ax 1), (B x.2).1 < 1/4 :=
    (B.continuous.comp continuous_snd).fst.continuousAt.eventually
      (gt_mem_nhds (by simp [ax,b]))
  filter_upwards [small,continuous_fst.continuousAt.eventually
      (lt_mem_nhds (show 0 < (ax 1).1 from one_pos)),
    continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem
      (show (ax 1).2 ∈ Poly.inner from zero_inner))] with x small pos inn m
  have h := cube_iff.mp m
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos pos] at h
  have a := ((max_choice x.1 ‖x.2‖).resolve_right
    (fun q => (inner_iff.mp inn).ne (q.symm.trans h))).symm.trans h
  change x.1 - f (B x.2) = 0
  unfold f
  rw [a,max_eq_left (by linarith : 4*(B x.2).1-1 ≤ 0)]
  ring

end
end Tame.Matching

end
