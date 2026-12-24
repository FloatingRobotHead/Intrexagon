module

public import OneActive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Rear
open Set Topology Filter
noncomputable section

def Straddles (K : Knot) (P : Set Space) (X : Space) (t : ℝ) : Prop :=
  t ∈ interior (K.curve ⁻¹' P) ∧
    ∀ F : Space →ₗ[ℝ] ℝ, F (K.curve t-X) = 0 → (∃ C ∈ P, F (C-X) ≠ 0) →
      ∀ U ∈ 𝓝 t, (∃ a ∈ U, K.curve a ∈ P ∧ F (K.curve a-X) < 0) ∧
        ∃ b ∈ U, K.curve b ∈ P ∧ 0 < F (K.curve b-X)

variable {K : Knot} {P : Set Space} {X : Space} {t : ℝ} {τ : ℝ}

theorem Straddles.inactive (h : Straddles K P X t) : K.curve t ∉ K.activeImage P := by
  rw [K.curve_mem_activeImage_iff]
  exact fun a => a.2 h.1

theorem active_or_weak (cp : IsClosed P) (ht : K.curve t ∈ P)
    (fail : ¬ Straddles K P X t) : K.curve t ∈ K.activeImage P ∨ WeakPlaneSide K P X t := by
  by_cases interiorHit : t ∈ interior (K.curve ⁻¹' P)
  · right
    by_contra no
    apply fail
    refine ⟨interiorHit,fun F f c U hu => ?_⟩
    have near : ∀ᶠ s in 𝓝 t, s ∈ U ∧ K.curve s ∈ P :=
      inter_mem hu (mem_interior_iff_mem_nhds.mp interiorHit)
    constructor
    · by_contra! absent
      exact no ⟨F,f,c,near.mono fun a h => ⟨h.2,absent a h.1 h.2⟩⟩
    by_contra! absent
    obtain ⟨C,hC,ne⟩ := c
    exact no ⟨-F,by simp [f],⟨C,hC,neg_ne_zero.mpr ne⟩,near.mono fun b h =>
      ⟨h.2,neg_nonneg.mpr (absent b h.1 h.2)⟩⟩
  left
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq cp]
  exact ⟨ht,interiorHit⟩

structure BoundaryStraddling (K : Knot) {τ : ℝ} (L : Set (Set Space)) (x : FrameBase τ) (l : LineParam) : Prop where
  good : through K l ∉ rationalLines K
  avoids : through K l ∉ L
  crosses : ∀ P ∈ Support.planes K, ∀ i j : Fin 4, vertices K 0 x i ≠ vertices K 0 x j →
    vertices K 0 x i ∈ P → vertices K 0 x j ∈ P →
    Straddles K P (vertices K 0 x j) (clock 0 x i) ∨
      Straddles K P (vertices K 0 x i) (clock 0 x j)

theorem straddling_cover (K : Knot) {τ : ℝ}
    (L : Set (Set Space)) (cl : L.Countable) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ z : FrameBase τ × LineParam, freeKey K z ∉ ⋃₀ E →
        (∀ k, vertices K 0 z.1 k ∈ through K z.2) → BoundaryStraddling K L z.1 z.2 := by
  obtain ⟨D,cd,sd,d⟩ := listed_lines_cover (τ := τ) K
    (cl.union (show (rationalLines K).Countable from countable_range _))
  obtain ⟨E,ce,se,e⟩ := contacts_cover (τ := τ) K
  refine ⟨D ∪ E,cd.union ce,fun U h => h.elim (sd U) (se U),?_⟩
  intro z miss on
  rw [sUnion_union,mem_union,not_or] at miss
  refine ⟨fun h => miss.1 (d z on (Or.inr h)),fun h => miss.1 (d z on (Or.inl h)),?_⟩
  intro P hp i j ij hi hj
  obtain ⟨A⟩ := plane_equation (K := K) ⟨P,hp⟩
  by_contra! fail
  apply miss.2
  refine e z on P hp i j ij hi hj ?_ ?_
  · rw [← clock_vertices K 0 z.1 i] at hi ⊢
    exact active_or_weak A.closed hi fail.1
  rw [← clock_vertices K 0 z.1 j] at hj ⊢
  exact active_or_weak A.closed hj fail.2

end
end Tame.Ray.Box.Rear

end
