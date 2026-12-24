module

public import Intrexagon.UpperExhaust
public import Intrexagon.SoloGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {t a b c i j k x y z L r : ℝ} {f g : ℝ → Strip} {Q D B V : Set ℝ} {F : Set Strip}
  {δ : ℝ} {M N : Strip ≃ₜ Strip} {v : Z} {H : Set Z}
open Engulf

theorem Ascent.inner (h : Ascent f L r t) : Ioo r t ⊆ Icc L t :=
  fun _ m => ⟨(h.cut.1.trans m.1).le,m.2.le⟩

theorem Ascent.exterior (h : Ascent f L r t) : Icc L r ⊆ Icc L t :=
  Icc_subset_Icc le_rfl h.cut.2.le

theorem Ascent.marks (h : Ascent f L r t) : t ∈ Icc L t ∧ r ∈ Icc L t :=
  ⟨right_mem_Icc.mpr (h.cut.1.trans h.cut.2).le,Ioo_subset_Icc_self h.cut⟩

theorem Ascent.nonpos (h : Ascent f L r t) : ∀ i ∈ Icc L t, (f i).1 ≤ 0 := by
  intro i m
  rcases m.2.eq_or_lt with g|g
  · subst i; exact h.zero.le
  exact (h.negative i ⟨m.1,g⟩).le

theorem Ascent.solo_gap {T : Set Z} (h : Ascent f L r t)
    (k : Graph.Thin T)
    (m : i ∈ Ioo r t) (y : (f i).2 = (f t).2)
    (o : ∃ j ∈ Icc L r, (f j).2 = (f t).2 ∧ (f j).1 < (f i).1)
    (wall : ∀ E : Set ℝ, IsCompact E → E.Nonempty →
      (∀ j ∈ E, j ∈ Icc L r ∧ (f j).2 = (f t).2 ∧ (f j).1 < (f i).1) →
      ∃ U, Side U (f t).2 ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝[Icc L t] j, (f x).2 ∈ closure U) ∧
        ∀ᶠ x in 𝓝 i, (f x).2 ∉ U ∧ ((f x).2 ∈ closure U → (f x).2 ∈ T)) :
    ∃ V ∈ 𝓝 i, SkyAt f L r t t {t} V := by
  obtain ⟨V,hV,cl,z,U,a⟩ := solo_of_gap (Q := Ico L r) h.cont h.inj h.inner h.exterior
    isCompact_Icc Ico_subset_Icc_self k m (fun v => m.1.not_ge v.2) y o wall
  have dis : Disjoint (Ioo r t) (Ico L r) := disjoint_left.mpr fun _ a b => a.1.not_gt b.2
  refine ⟨V,hV,solo_available a cl dis (h.cut.1.trans h.cut.2) h.cont h.inj h.small
    rfl ?_ (min 0) (continuous_const.min continuous_id)
    (fun _ m => min_eq_right (h.nonpos _ m)) (fun _ v => min_eq_right (lt_of_not_ge v).le)
    (fun _ my => (min_eq_left my).trans h.zero.symm)⟩
  rintro _ rfl
  exact ⟨h.marks.1,fun h => lt_irrefl _ h.2,rfl⟩

end
end Tame.Level

end
