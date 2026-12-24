module

public import EqualTaperCuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {l a b r : ℝ} {I : Set Space} {f : Space → ℝ}

theorem taper_sides (la : l < a) (br : b < r)
    (eq : I = K.curve '' Icc a b)
    (lo : ∀ s ∈ Icc l b, 0 ≤ f (K.curve s)) (hi : ∀ s ∈ Icc a r, f (K.curve s) ≤ 0) :
    ∀ {t s}, t < s → (∀ u ∈ Icc t s, K.curve u ∈ I) →
      (∀ᶠ v in 𝓝 t, 0 ≤ f (K.curve v)) ∧ (∀ᶠ v in 𝓝 s, f (K.curve v) ≤ 0) := by
  have near (t) (ht : K.curve t ∈ I) : ∀ᶠ v in 𝓝 t,
      (v ≤ t → 0 ≤ f (K.curve v)) ∧ (t ≤ v → f (K.curve v) ≤ 0) := by
    rw [eq] at ht
    obtain ⟨x,⟨ax,xb⟩,e⟩ := ht
    have c : Continuous (fun v : ℝ => x+(v-t)) :=
      continuous_const.add (continuous_id.sub continuous_const)
    have nb : Ioo l r ∈ 𝓝 (x+(t-t)) := by
      rw [sub_self,add_zero]
      exact Ioo_mem_nhds (la.trans_le ax) (xb.trans_lt br)
    filter_upwards [(c.tendsto t).eventually (eventually_mem_set.mpr nb)] with v hv
    have eqv : K.curve (x+(v-t)) = K.curve v := by rw [splice_shift e,add_sub_cancel]
    rw [← eqv]
    exact ⟨fun h => lo _ ⟨hv.1.le,(add_le_of_nonpos_right (sub_nonpos.mpr h)).trans xb⟩,
      fun h => hi _ ⟨ax.trans (le_add_of_nonneg_right (sub_nonneg.mpr h)),hv.2.le⟩⟩
  intro t s ts arc
  constructor
  · filter_upwards [near t (arc t (left_mem_Icc.mpr ts.le)),Iio_mem_nhds ts] with v sign hv
    rcases le_total v t with e|e
    · exact sign.1 e
    exact (near v (arc v ⟨e,hv.le⟩)).self_of_nhds.1 le_rfl
  filter_upwards [near s (arc s (right_mem_Icc.mpr ts.le)),Ioi_mem_nhds ts] with v sign hv
  rcases le_total s v with e|e
  · exact sign.2 e
  exact (near v (arc v ⟨hv.le,e⟩)).self_of_nhds.2 le_rfl

end
end Tame.Ray.Box.Common

end
