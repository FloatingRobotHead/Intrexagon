module

public import Intrexagon.GroundExhaust
public import Intrexagon.SoloGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {t a b c i j k x y z r R : ℝ} {f g : ℝ → Strip} {Q D B V : Set ℝ} {F : Set Strip}
  {δ : ℝ} {M N : Strip ≃ₜ Strip} {v : Z} {H : Set Z}
open Engulf

theorem Landing.inner (h : Landing f t r R) : Ioo t r ⊆ Icc t R :=
  fun _ m => ⟨m.1.le,(m.2.trans h.cut.2).le⟩

theorem Landing.exterior (h : Landing f t r R) : Icc r R ⊆ Icc t R :=
  Icc_subset_Icc h.cut.1.le le_rfl

theorem Landing.marks (h : Landing f t r R) : t ∈ Icc t R ∧ r ∈ Icc t R :=
  ⟨left_mem_Icc.mpr (h.cut.1.trans h.cut.2).le,Ioo_subset_Icc_self h.cut⟩

theorem Landing.nonneg (h : Landing f t r R) : ∀ i ∈ Icc t R, 0 ≤ (f i).1 := by
  intro i m
  rcases m.1.eq_or_lt with g|g
  · subst i; exact h.zero.ge
  exact (h.positive i ⟨g,m.2⟩).le

theorem Landing.solo_gap {T : Set Z} (h : Landing f t r R)
    (q : (f r).2 = (f t).2) (k : Graph.Thin T)
    (m : i ∈ Ioo t r) (y : (f i).2 = (f t).2)
    (o : ∃ j ∈ Icc r R, (f j).2 = (f t).2 ∧ (f j).1 < (f i).1)
    (wall : ∀ E : Set ℝ, IsCompact E → E.Nonempty →
      (∀ j ∈ E, j ∈ Icc r R ∧ (f j).2 = (f t).2 ∧ (f j).1 < (f i).1) →
      ∃ U, Side U (f t).2 ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝[Icc t R] j, (f x).2 ∈ closure U) ∧
        ∀ᶠ x in 𝓝 i, (f x).2 ∉ U ∧ ((f x).2 ∈ closure U → (f x).2 ∈ T)) :
    ∃ V ∈ 𝓝 i, GroundAt f t r R t {t,r} V := by
  obtain ⟨V,hV,cl,z,U,a⟩ := solo_of_gap (Q := Ioc r R) h.cont h.inj h.inner h.exterior
    isCompact_Icc Ioc_subset_Icc_self k m (fun v => m.2.not_ge v.1) y o wall
  have dis : Disjoint (Ioo t r) (Ioc r R) := disjoint_left.mpr fun _ a b => a.2.not_gt b.1
  refine ⟨V,hV,solo_available a cl dis (h.cut.1.trans h.cut.2) h.cont h.inj h.small
    (Or.inl rfl) ?_ (max 0) (continuous_const.max continuous_id)
    (fun _ m => max_eq_right (h.nonneg _ m)) (fun _ v => max_eq_right (lt_of_not_ge v).le)
    (fun _ my => (max_eq_left my).trans h.zero.symm)⟩
  rintro _ (rfl|rfl)
  · exact ⟨h.marks.1,fun h => lt_irrefl _ h.1,rfl⟩
  exact ⟨h.marks.2,fun h => lt_irrefl _ h.2,q⟩

end
end Tame.Level

end
