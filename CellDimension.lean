module
public import FlatCover

@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace FiniteCells
variable [FiniteDimensional ℝ E] {J : Type} [Fintype J] (A : FiniteCells E J)

theorem point_marked_iff {M : Set E}
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) :
    A.point u ∈ M ↔ ∀ i, u i ≠ 0 → A.center i ∈ M := by
  obtain ⟨i,hi,h,s⟩ := A.point_label hu
  constructor
  · intro p j hj
    exact sat _ p _ (by rw [h,A.center_label]; exact s j hj)
  exact fun c => sat _ (c i hi) _ (by rw [h,A.center_label])

theorem tangent_signs (i : A.V) :
    ∀ᶠ v in 𝓝 (0 : A.tangent i), A.label (A.center i) ⊆ A.label (A.center i + v.val) := by
  let g := fun v : A.tangent i => A.center i + v.val
  have z : g 0 = A.center i := by simp [g]
  change ∀ᶠ v in 𝓝 (0 : A.tangent i), A.label (A.center i) ⊆ A.label (g v)
  rw [← z]
  apply A.signs_near (g := g) (continuous_const.add continuous_subtype_val)
  intro j e v
  rw [z] at e
  unfold g AffineTest.eval
  rw [map_add,A.mem_tangent.mp v.property j e,add_zero]
  exact e

theorem rank_dim {k : ℕ} {u : A.V → ℝ} (hu : A.Coords u)
    (bound : ∀ i, u i ≠ 0 → A.rank i < k) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ k := by
  have inj : InjOn A.rank {i | u i ≠ 0} := fun i hi j hj => A.rank_inj (hu.2.2 i j hi hj)
  have sub (i) (hi : u i ≠ 0) : A.rank i ∈ (↑(Finset.range k) : Set ℕ) :=
    Finset.mem_range.mpr (bound i hi)
  exact (Set.ncard_le_ncard_of_injOn A.rank sub inj).trans_eq (by rw [Set.ncard_coe_finset,Finset.card_range])

theorem cover_dim {M : Set E} {k : ℕ} (poly : FlatCover M k)
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) (p : A.point u ∈ M) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ k + 1 := by
  apply A.rank_dim hu
  intro i hi
  exact Nat.lt_succ_of_le (poly.rank (A.center i) (A.tangent i).subtype Subtype.val_injective
    ((A.tangent_signs i).mono fun _ h => sat _ ((A.point_marked_iff sat hu).mp p i hi) _ h))

theorem flat_dim {k : ℕ} (h : FlatCover A.region k) (x : A.V → ℝ)
    (hx : x ∈ A.K.points) : ({i | x i ≠ 0} : Set A.V).ncard ≤ k + 1 := by
  have sat : ∀ y ∈ A.region, ∀ z, A.label y ⊆ A.label z → z ∈ A.region :=
    fun y hy z s => A.saturated y hy z (A.sub_iff.mp s).1 (A.sub_iff.mp s).2
  exact A.cover_dim h sat hx (A.point_in_region hx)

end FiniteCells
end
end WeakSakuma
end
