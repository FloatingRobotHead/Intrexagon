module

public import Intrexagon.ChooseCamera
public import Intrexagon.MateSeparation
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

structure Family (J : Camera) (K : Knot) (t : ℝ) (C : Set ℝ) : Prop where
  faithful : Faithful J
  cp : IsCompact C
  time : C ⊆ Ioo t (t+1)
  level : ∀ p ∈ C, Flat (signal J K t) p
  good : ∃ p ∈ C, 0 < J.L (ray K p t)
  misses : ∀ w, Dense {p : C | value (J.X ∘ K.curve) (J.L ∘ K.curve) w p ≠ 0}

variable {J : Camera} {K : Knot} {p t : ℝ} {C : Set ℝ}

theorem Family.plane (a : Family J K t C) (pc : p ∈ C) :
    signal J K p = signal J K t := by
  have ep : signal J K t p = 0 := (a.level p pc).self_of_nhds
  funext i
  simp only [signal,Function.comp_apply,Horizontal.change_origin K t p i,map_sub,
    show J.Y (ray K t p) = 0 from ep,sub_zero]

theorem Family.clean (a : Family J K t C) :
    ∀ᶠ q : C in residual C, NoTies J K q t := by
  filter_upwards [clean_generic (J.X.continuous.comp K.continuous)
    (J.L.continuous.comp K.continuous) (catalog_countable (signal J K t) t) a.misses] with q hq
  unfold NoTies
  rw [a.plane q.property]
  exact hq

theorem Family.near (a : Family J K t C) (pc : p ∈ C) (x : ℝ) :
    ∃ᶠ u in 𝓝 p, signed J K p x u ≠ 0 := by
  apply frequently_iff.mpr
  intro W hW
  obtain ⟨G,sub,op,mem⟩ := mem_nhds_iff.mp hW
  obtain ⟨q,qg,ne⟩ := (a.misses (through J K p x)).inter_open_nonempty
    ((Subtype.val : C → ℝ) ⁻¹' G) (op.preimage continuous_subtype_val) ⟨⟨p,pc⟩,mem⟩
  exact ⟨q,sub qg,by rwa [← through_apply]⟩

theorem back_point (K : Knot) (t : ℝ) : K.back.curve (backwards t) = K.curve t := by
  simp [Knot.back,backwards,K.periodic t]

theorem Family.back (a : Family J K t C) : Family J K.back (backwards t) (revSet C) := by
  refine ⟨a.faithful,a.cp.image (Homeomorph.neg ℝ).continuous,?_,?_,?_,?_⟩
  · rintro _ ⟨p,pc,rfl⟩
    obtain ⟨tp,pt⟩ := a.time pc
    change -p ∈ Ioo (backwards t) (backwards t + 1)
    exact ⟨back_lt_neg.mpr pt,by rwa [back_add_one,neg_lt_neg_iff]⟩
  · rintro _ ⟨p,pc,rfl⟩
    change ∀ᶠ v in 𝓝 (-p), signal J K.back (backwards t) v = 0
    have e : Tendsto Neg.neg (𝓝 (-p)) (𝓝 p) := by simpa using continuous_neg.tendsto (-p)
    filter_upwards [e.eventually (a.level p pc)] with v hv
    simpa only [signal,Function.comp_apply,ray,back_point,
      show K.back.curve v = K.curve (-v) from rfl] using hv
  · obtain ⟨p,pc,g⟩ := a.good
    exact ⟨-p,mem_image_of_mem (Homeomorph.neg ℝ) pc,by rwa [back_ray]⟩
  intro w
  let e := (Homeomorph.neg ℝ).image C
  apply Dense.mono _ (e.surjective.denseRange.dense_image e.continuous (a.misses w))
  rintro _ ⟨p,hp,rfl⟩
  change value (J.X ∘ K.back.curve) (J.L ∘ K.back.curve) w (-(p:ℝ)) ≠ 0
  simpa [value,Knot.back] using hp

theorem Family.reverse_clean (a : Family J K t C) :
    ∀ᶠ q : C in residual C, NoTies J K.back (-q.val) (backwards t) := by
  let e := (Homeomorph.neg ℝ).image C
  exact (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually a.back.clean

end
end Tame.Level

end
