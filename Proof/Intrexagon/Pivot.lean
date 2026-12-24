module

public import Intrexagon.Vary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Horizontal Filter Topology Set
noncomputable section

variable {K : Knot} {J : Camera} {U : Set ℝ} {p : ℝ}

theorem pivot_of_plus (hu : U ∈ 𝓝 p) (flat : ∀ i ∈ U, signal J K p i = 0)
    (plus : Plus (fun u => (tilt J K p u).1) p) :
    Pivot (viewers J K p U) := by
  have mr : Continuous (ray K p) := K.continuous.sub continuous_const
  let s (u : ℝ) := (tilt J K p u).1
  let e (u : ℝ) := (tilt J K p u).2
  have cs : Continuous s := (J.X.continuous.comp mr).neg
  have ce : Continuous e := J.L.continuous.comp mr
  have es : s p = 0 := by simp [s,tilt,ray]
  have ee : e p = 0 := by simp [e,tilt,ray]
  refine ⟨base_mem J K (mem_of_mem_nhds hu),?_⟩
  intro W hW
  have ew : e ⁻¹' W ∈ 𝓝 p := (ce.tendsto p) (by rwa [ee])
  obtain ⟨a,b,hp,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu ew)
  obtain ⟨u,um,up⟩ := frequently_iff.mp plus (Ioo_mem_nhds hp.1 hp.2)
  change 0 < s u at up
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds up)]
    with z zp zu
  have bet : z ∈ Icc (s p) (s u) := ⟨es.trans_le (le_of_lt zp),le_of_lt zu⟩
  obtain ⟨q,hq,eq⟩ := isPreconnected_Ioo.intermediate_value hp um cs.continuousOn bet
  exact ⟨e q,(sub hq).2,q,(sub hq).1,flat q (sub hq).1,Prod.ext eq rfl⟩

theorem pivot_of_near (hu : U ∈ 𝓝 p) (flat : ∀ i ∈ U, signal J K p i = 0)
    (x : ℝ) (n : ∃ᶠ u in 𝓝 p, signed J K p x u ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ Pivot (viewers (reframe J s x) K p U) := by
  by_cases a : ∃ᶠ u in 𝓝 p, signed J K p x u < 0
  · refine ⟨1,one_ne_zero,pivot_of_plus hu flat ?_⟩
    apply a.mono
    intro u h
    simpa [tilt,reframe,signed] using h
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,pivot_of_plus hu flat ?_⟩
    apply (n.and_eventually (not_frequently.mp a)).mono
    intro u h
    have pos : 0 < signed J K p x u := lt_of_le_of_ne (le_of_not_gt h.2) (Ne.symm h.1)
    simpa [tilt,reframe,signed] using pos

end
end Tame.Support

end
