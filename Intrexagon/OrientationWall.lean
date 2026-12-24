module

public import Intrexagon.OrientationTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
variable {x y z v : R3} {U D : Set R3} {A B : Piece} {P : Set Piece} {L : Test} {T : Set Test}
  {f : R3 → R3} {r t s : ℝ}

theorem tests (fin : P.Finite) :
    ∃ T : Set Test, T.Finite ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
      ∃ L ∈ T, L ≠ 0 ∧ ∀ z, A z = B z → L z = 0 := by
  let c : Set (R3 →ᵃ[ℝ] ℝ) :=
    {AffineMap.fst,AffineMap.fst.comp AffineMap.snd,AffineMap.snd.comp AffineMap.snd}
  have t : c.Finite := by unfold c; simp
  refine ⟨_,t.image2 (fun l A => l.comp A) (fin.image2 (· - ·) fin),?_⟩
  intro A a B b n
  have j : ∃ l ∈ c, l.comp (A-B) ≠ 0 := by
    by_contra! h
    apply n
    ext z
    · exact sub_eq_zero.mp (show (A z).1 - (B z).1 = 0 from
        congrArg (fun J : Test => J z) (h _ (mem_insert _ _)))
    · exact sub_eq_zero.mp (show (A z).2.1 - (B z).2.1 = 0 from
        congrArg (fun J : Test => J z) (h _ (mem_insert_of_mem _ (mem_insert _ _))))
    exact sub_eq_zero.mp (show (A z).2.2 - (B z).2.2 = 0 from
      congrArg (fun J : Test => J z) (h (AffineMap.snd.comp AffineMap.snd) (Or.inr (Or.inr rfl))))
  obtain ⟨l,m,k⟩ := j
  refine ⟨_,mem_image2.mpr ⟨l,m,_,mem_image2.mpr ⟨A,a,B,b,rfl⟩,rfl⟩,k,?_⟩
  intro z e
  change l (A z - B z) = 0
  rw [e,sub_self]
  rcases m with e|e|e <;> subst l <;> rfl

theorem frequent_pos (ne : L ≠ 0) (h : L z = 0) : ∃ᶠ y in 𝓝 z, 0 < L y := by
  have a : ∃ y, 0 < L y := by
    by_contra! n
    apply ne
    ext y
    have t := n (AffineMap.lineMap z y (-1:ℝ))
    rw [L.apply_lineMap,AffineMap.lineMap_apply_ring,h] at t
    exact show L y = 0 from by linarith [n y]
  obtain ⟨y,m⟩ := a
  have p := (AffineMap.lineMap z y : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.tendsto 0
  rw [AffineMap.lineMap_apply_zero] at p
  intro k
  obtain ⟨t,b,q⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (p.eventually k)).exists
  apply q
  rw [L.apply_lineMap,AffineMap.lineMap_apply_ring,h,mul_zero,zero_add]
  exact mul_pos b m

theorem one_side (fin : P.Finite) (c : ContinuousOn f D) (conv : Convex ℝ D)
    (w : ∀ y ∈ D, ∃ A ∈ P, f y = A y)
    (u : ∀ y ∈ D, 0 < L y → ∀ A ∈ P, ∀ B ∈ P, f y = A y → f y = B y → A = B)
    (m : ∃ x ∈ D, 0 < L x) :
    ∃ A : Piece, ∀ y ∈ D, 0 ≤ L y → f y = A y := by
  choose! G a b using w
  obtain ⟨x,h,p⟩ := m
  let U := D ∩ L ⁻¹' Ioi 0
  have j : Convex ℝ U := conv.inter ((convex_Ioi _).affine_preimage L)
  have r (y) (t : y ∈ U) : ∀ᶠ v in 𝓝[U] y, G y = G v := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (active c t.1 fin),
      self_mem_nhdsWithin] with v i k
    exact u y t.1 t.2 _ (a y t.1) _ (a v k.1) (b y t.1) (i _ (a v k.1) k.1 (b v k.1))
  have e (y) (t : y ∈ U) : f y = G x y := by
    have d : G y = G x := j.isPreconnected.induction₂ (fun y v => G y = G v) r
      (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ l => l.symm) t ⟨h,p⟩
    rw [← d,b y t.1]
  refine ⟨G x,fun y t l => ?_⟩
  have s := (AffineMap.lineMap y x : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.tendsto 0
  rw [AffineMap.lineMap_apply_zero] at s
  have v : Tendsto (AffineMap.lineMap y x) (𝓝[>] (0:ℝ)) (𝓝[D] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨s.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with u q z
    rw [AffineMap.lineMap_apply_module]
    exact conv t h (by linarith [show u < 1 from z]) (le_of_lt q) (by ring)
  apply tendsto_nhds_unique (Tendsto.comp (c y t) v)
  apply (Tendsto.comp ((G x).continuous_of_finiteDimensional.tendsto y) (tendsto_nhdsWithin_iff.mp v).1).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),v self_mem_nhdsWithin] with u q z i
  apply Eq.symm
  apply e _ ⟨i,?_⟩
  change 0 < L (AffineMap.lineMap y x u)
  rw [L.apply_lineMap,AffineMap.lineMap_apply_ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (le_of_lt z)) l) (mul_pos q p)

end
end Tame.Orientation

end
