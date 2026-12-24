module
public import RegularPoint

@[expose] public section
namespace WeakSakuma
open Set Filter Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {P L : Set (AffineSubspace ℝ E)} {J : Type} {test : J → AffineTest E}

private theorem zero_on_half_segment {u v t : ℝ} (lo : 0 ≤ t) (hi : t < 1)
    (pos : 0 ≤ u → 0 ≤ v) (neg : u ≤ 0 → v ≤ 0) :
    (1-t)*u + t*v = 0 ↔ u = 0 := by
  rcases lt_trichotomy u 0 with h|h|h
  · have n := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hi) h)
      (mul_nonpos_of_nonneg_of_nonpos lo (neg h.le))
    exact iff_of_false n.ne h.ne
  · have z := le_antisymm (neg h.le) (pos h.ge)
    simp [z,h]
  · have p := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) h)
      (mul_nonneg lo (pos h.le))
    exact iff_of_false p.ne' h.ne'

theorem saturated_of_zero_sets [FiniteDimensional ℝ E] [Finite J] {U : Set E}
    (closed : IsClosed S) (dense : S ⊆ closure (S ∩ U))
    (op : ∀ z ∈ U, ∃ D : Set E, ∀ w,
      (∀ j, (test j).eval w = 0 ↔ (test j).eval z = 0) →
      w ∈ D ∧ (w ∈ S → S ∈ 𝓝[D] w))
    (x : E) (hx : x ∈ S) (y : E)
    (pos : ∀ j, 0 ≤ (test j).eval x → 0 ≤ (test j).eval y)
    (neg : ∀ j, (test j).eval x ≤ 0 → (test j).eval y ≤ 0) : y ∈ S := by
  obtain ⟨z,hz,mem,u⟩ :=
    mem_closure_iff_nhds.mp (dense hx) _ (AffineTest.weak_near test x)
  obtain ⟨D,h⟩ := op z u
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap z y
  have cf : Continuous f := AffineMap.lineMap_continuous
  have path (t : ℝ) (ht : t ∈ Ico 0 1) : f t ∈ D ∧ (f t ∈ S → S ∈ 𝓝[D] (f t)) := by
    apply h
    intro j
    rw [show f t = _ from AffineMap.lineMap_apply_module _ _ t,
      AffineTest.eval_mix _ _ _ (sub_add_cancel _ _)]
    exact zero_on_half_segment ht.1 ht.2 ((pos j) ∘ (hz j).1) ((neg j) ∘ (hz j).2)
  have sub : Icc (0:ℝ) 1 ⊆ f ⁻¹' S := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((closed.preimage cf).inter isClosed_Icc) (by simpa [f] using mem)
    rintro t ⟨m,ht⟩
    have near : ∀ᶠ s in 𝓝[>] t, s ∈ Ico (0:ℝ) 1 :=
      ((show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin).and ((gt_mem_nhds ht.2).filter_mono nhdsWithin_le_nhds)).mono
        fun _ h => ⟨ht.1.trans h.1.le,h.2⟩
    have ct : Tendsto f (𝓝[>] t) (𝓝[D] (f t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cf.continuousWithinAt,near.mono fun _ hs => (path _ hs).1⟩
    exact ct ((path t ht).2 m)
  simpa [f] using sub (right_mem_Icc.mpr zero_le_one)

theorem saturated_of_regular [FiniteDimensional ℝ E] [Fintype J]
    (closed : IsClosed S) (dense : S ⊆ closure {x ∈ S | ∃ p, PlaneRegular P L x p})
    (op : ∀ x ∈ S, ∀ p, PlaneRegular P L x p → S ∈ 𝓝[↑p] x)
    (tests : ∀ a ∈ P ∪ L, ∃ U : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ U, (test j).eval x = 0) :
    ∀ x ∈ S, ∀ y : E,
      (∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y) →
      (∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0) → y ∈ S := by
  intro x hx y pos neg
  refine saturated_of_zero_sets (test := test) (U := {z | ∃ p, PlaneRegular P L z p})
    closed dense ?_ x hx y pos neg
  rintro z ⟨p,hp,hz,uniq,off⟩
  refine ⟨p,fun w zero => ?_⟩
  have same (a) (ha : a ∈ P ∪ L) : w ∈ a ↔ z ∈ a := by
    obtain ⟨U,eq⟩ := tests a ha
    rw [eq,eq]
    exact forall_congr' fun j => forall_congr' fun _ => zero j
  have hw := (same p (.inl hp)).mpr hz
  exact ⟨hw,fun m => op _ m p ⟨hp,hw,
    fun q hq h => uniq q hq ((same q (.inl hq)).mp h),
    fun l hl h => off l hl ((same l (.inr hl)).mp h)⟩⟩

end
end WeakSakuma
end
