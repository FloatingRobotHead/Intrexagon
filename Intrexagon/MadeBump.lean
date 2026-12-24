module

public import Intrexagon.RiseBounded

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
theorem along {d : U} (nd : d ≠ 0) :
    ∃ (Z : Submodule ℝ U) (L : U ≃L[ℝ] (ℝ × Z)),
      ∀ p, L.symm p = p.1 • d + p.2.val := by
  obtain ⟨l,h⟩ := SeparatingDual.exists_eq_one (R := ℝ) nd
  let i : ℝ →L[ℝ] U := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  have inv : RightInverse i l := by intro x; simp [i,h]
  exact ⟨_,ContinuousLinearEquiv.equivOfRightInverse l i inv,fun _ => rfl⟩

variable [ProperSpace U]

theorem move_along {f : U → ℝ} (l : ∀ x y, |f x - f y| ≤ dist x y)
    {r : ℝ} (t : 0 < r) (a : ∀ x, f x ∈ Icc 0 r) (v : U) (b : ‖v‖ < r) :
    ∃ E : U ≃ₜ U, Made E ∧ ∀ x, E x = x + (f x / r) • v := by
  by_cases n : v = 0
  · exact ⟨Homeomorph.refl _,made_refl _,fun _ => by simp [n]⟩
  have : FiniteDimensional ℝ U := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨Z,L,eq⟩ := along n
  let : ProperSpace Z := FiniteDimensional.proper ℝ Z
  let d (z : ℝ × Z) := f (L.symm z) / r
  have c : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using l x y).continuous
  have cd : Continuous d := (c.comp L.symm.continuous).div_const _
  have bd (z) : |d z| ≤ 1 := by
    unfold d
    rw [abs_of_nonneg (div_nonneg (a (L.symm z)).1 t.le)]
    exact (div_le_one t).mpr (a _).2
  have inc (x y : ℝ × Z) (e : x.2 = y.2) (h : x.1 < y.1) : x.1 + d x < y.1 + d y := by
    have q := l (L.symm x) (L.symm y)
    have u0 : dist (L.symm x) (L.symm y) = (y.1-x.1) * ‖v‖ := by
      rw [eq x,eq y,e,dist_add_right,dist_comm,dist_eq_norm,← sub_smul,
        norm_smul_of_nonneg (sub_nonneg.mpr h.le)]
    rw [u0] at q
    have u := (le_abs_self _).trans_lt (q.trans_lt
      (mul_lt_mul_of_pos_left b (sub_pos.mpr h)))
    have w := (div_lt_iff₀ t).mpr u
    rw [sub_div] at w
    unfold d
    linarith only [w]
  obtain ⟨H,m,q⟩ := Flow.rising_product cd bd inc
  let E := (L.toHomeomorph.trans H).trans L.symm.toHomeomorph
  have u (x) : E x = x + (f x / r) • v := by
    change L.symm (H (L x)) = _
    have k := eq (L x)
    rw [L.symm_apply_apply] at k
    rw [q,eq,add_smul]
    simp only [d,L.symm_apply_apply]
    rw [add_right_comm,← k]
  have h := (linear L).made
  exact ⟨E,(h.trans m).trans h.symm,u⟩

theorem bump {x y : U} {r : ℝ} (near : dist y x < r) :
    ∃ L : U ≃ₜ U, Made L ∧ L x = y ∧ ∀ z ∉ ball x r, L z = z := by
  let f (z : U) := max (r-dist z x) 0
  have pos := dist_nonneg.trans_lt near
  have lip (z w) : |f z - f w| ≤ dist z w := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left,dist_comm z w]
    exact abs_dist_sub_le w z x
  have bd (z) : f z ∈ Icc 0 r :=
    ⟨le_max_right _ _,max_le (sub_le_self _ dist_nonneg) pos.le⟩
  obtain ⟨L,h,e⟩ := move_along lip pos bd (y-x) (by rwa [← dist_eq_norm])
  refine ⟨L,h,?_,fun z hz => ?_⟩
  · simp [e,f,max_eq_left pos.le,pos.ne']
  simp [e,f,max_eq_right (sub_nonpos.mpr (not_lt.mp (mt mem_ball.mpr hz)))]

end
end Tame.PL

end
