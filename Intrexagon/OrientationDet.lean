module

public import Intrexagon.OrientationWall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
variable {x y z v : R3} {D : Set R3} {A B : Piece} {L : Test} {f : R3 → R3} {r t : ℝ}

theorem add_rule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : R3 →ᵃ[ℝ] E) (x y : R3) : a (x + y) = a.linear x + a y := a.map_vadd y x

theorem no_kernel (n : D ∈ 𝓝 z) (i : InjOn f D) (h : L z = 0)
    (a : ∀ y ∈ D, 0 ≤ L y → f y = A y) (b : ∀ y ∈ D, L y ≤ 0 → f y = B y)
    (u : t ∈ Icc (0:ℝ) 1) (v : R3)
    (p : 0 ≤ L.linear v)
    (q : (1-t) • A.linear v + t • B.linear v = 0) : v = 0 := by
  have d (x : R3) : ∀ᶠ δ : ℝ in 𝓝 0, δ • x + z ∈ D := by
    have c : Continuous (fun δ : ℝ => δ • x + z) :=
      (continuous_id.smul continuous_const).add continuous_const
    exact c.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨δ,k,l,m⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((d ((1-t) • v)).and (d (-(t • v))))).exists
  have j := mem_of_mem_nhds n
  have e := (a z j h.ge).symm.trans (b z j h.le)
  have w := i l m (by
    rw [a _ l (by rw [add_rule,map_smul,map_smul,h,add_zero]; exact mul_nonneg k.le (mul_nonneg (sub_nonneg.mpr u.2) p)),
      b _ m (by rw [add_rule,map_smul,map_neg,map_smul,h,add_zero]; exact mul_nonpos_of_nonneg_of_nonpos k.le (neg_nonpos.mpr (mul_nonneg u.1 p))),
      add_rule,add_rule,map_smul,map_smul,map_smul,map_neg,map_smul,e,
      eq_neg_of_add_eq_zero_left q])
  have r := (smul_right_inj k.ne').mp (add_right_cancel w)
  have := add_eq_zero_iff_eq_neg.mpr r
  simpa [sub_smul,sub_add_cancel] using this

theorem nonsingular (n : D ∈ 𝓝 z) (i : InjOn f D) (h : L z = 0)
    (a : ∀ y ∈ D, 0 ≤ L y → f y = A y) (b : ∀ y ∈ D, L y ≤ 0 → f y = B y)
    (u : t ∈ Icc (0:ℝ) 1) :
    LinearMap.det ((1-t) • A.linear + t • B.linear) ≠ 0 := by
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff]
  apply LinearMap.ker_eq_bot'.mpr
  intro v e
  change (1-t) • A.linear v + t • B.linear v = 0 at e
  rcases le_total 0 (L.linear v) with l|l
  · exact no_kernel n i h a b u v l e
  have := no_kernel n i h a b u (-v) (by simpa using l) (by
    rw [map_neg,map_neg,smul_neg,smul_neg,← neg_add,e,neg_zero])
  exact neg_eq_zero.mp this

def detSign (A : Piece) := dir A.linear.det

theorem fold_sign (n : D ∈ 𝓝 z) (i : InjOn f D) (h : L z = 0)
    (a : ∀ y ∈ D, 0 ≤ L y → f y = A y) (b : ∀ y ∈ D, L y ≤ 0 → f y = B y) :
    detSign A = detSign B ∧ detSign A ≠ 0 := by
  let F (t : ℝ) := LinearMap.det ((1-t) • A.linear + t • B.linear)
  have c : Continuous F := by
    let a' := LinearMap.toContinuousLinearMap A.linear
    let b' := LinearMap.toContinuousLinearMap B.linear
    have m : Continuous (fun t : ℝ => (1-t) • a' + t • b') := by fun_prop
    exact ContinuousLinearMap.continuous_det.comp m
  have e : F 0 = A.linear.det := by simp [F]
  have d : F 1 = B.linear.det := by simp [F]
  have j : 0 ∉ F '' Icc (0:ℝ) 1 := by
    rintro ⟨t,u,p⟩
    exact nonsingular n i h a b u p
  have k : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have l : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  unfold detSign
  rw [← e,← d]
  refine ⟨?_,dir_ne.mpr (nonsingular n i h a b k)⟩
  rcases lt_or_gt_of_ne (show F 0 ≠ 0 from nonsingular n i h a b k) with p|p
  · have t : F 1 < 0 := lt_of_not_ge fun m =>
      j (isPreconnected_Icc.intermediate_value k l c.continuousOn ⟨p.le,m⟩)
    rw [dir_neg p,dir_neg t]
  have t : 0 < F 1 := lt_of_not_ge fun m =>
    j (isPreconnected_Icc.intermediate_value l k c.continuousOn ⟨m,p.le⟩)
  rw [dir_pos p,dir_pos t]

end
end Tame.Orientation

end
