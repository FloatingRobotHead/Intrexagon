module

public import Intrexagon.DoublePoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Double
open Set Function Topology Filter Metric WeakSakuma.Puncture Matching Poly
open scoped OnePoint
noncomputable section

theorem circle_closed : IsClosed circle := by
  rw [← line_round]
  apply unwrap.isClosedMap
  rw [OnePoint.isClosed_iff_of_mem (Or.inl rfl : ∞ ∈ line)]
  have e : OnePoint.some ⁻¹' line = {x : WeakSakuma.R3 | x.2 = 0} := by
    ext x
    simp only [line,mem_preimage,mem_insert_iff,OnePoint.coe_ne_infty,false_or,
      mem_range,OnePoint.coe_injective.eq_iff,mem_ofPred_eq]
    exact ⟨by rintro ⟨s,rfl⟩; rfl,fun h => ⟨x.1,Prod.ext rfl h.symm⟩⟩
  rw [e]
  exact isClosed_eq continuous_snd continuous_const

theorem affine {K : Knot} {M : Sphere ≃ₜ Sphere} (h : M '' Turn.track K = circle) :
    ∃ G : Space ≃ₜ Space, G '' range K.curve = roundCircle ∧
      ∀ p : Space, M p = unwrap (ax 1) →
        ∀ᶠ x : Space in 𝓝 p, M x ∈ unwrap '' (OnePoint.some '' cube) → G x 0 = 0 := by
  let N := M.trans unwrap.symm
  have l : N '' Turn.track K = line := by
    change (unwrap.symm ∘ M) '' _ = _
    rw [image_comp,h,← line_round,Homeomorph.image_symm,unwrap.injective.preimage_image]
  have off : N ∞ ∉ line := by
    rw [← l,N.injective.mem_set_image]
    exact OnePoint.infty_notMem_image_coe
  obtain ⟨A,b,c,t⟩ := reset_axis off
  let J := A.onePointCongr.trans unwrap
  obtain ⟨G,g⟩ := restrict (H := N.trans J) c
  refine ⟨G,?_,?_⟩
  · apply OnePoint.coe_injective.image_injective
    change OnePoint.some '' (G '' range K.curve) = circle
    have d : (J ∘ N) '' Turn.track K = circle := by
      rw [image_comp,l]
      change (unwrap ∘ A.onePointCongr) '' line = _
      rw [image_comp,b,line_round]
    rw [image_image,← d,Turn.track,image_image]
    exact image_congr fun x _ => (g x).symm
  have flat : ∀ᶠ z in 𝓝 (↑(ax 1) : World), z ∈ OnePoint.some '' cube →
      ∀ u : Space, J z = ↑u → u 0 = 0 := by
    rw [OnePoint.nhds_coe_eq,eventually_map]
    filter_upwards [t] with z q m u e
    have a := q (OnePoint.coe_injective.mem_set_image.mp m)
    let v := toR3.symm (A z + (0,1/2,0))
    change WeakSakuma.Puncture.swap north v = (↑u : Sphere) at e
    by_cases r : v = north
    · rw [r,swap_self] at e
      exact (OnePoint.infty_ne_coe u e).elim
    rw [swap_of_ne r,OnePoint.coe_injective.eq_iff] at e
    have v0 : v 0 = 0 := (add_zero _).trans a
    rw [← e]
    simp [invAt,v0,north]
  intro p e
  have lim : Tendsto (fun x : Space => N x) (𝓝 p) (𝓝 (↑(ax 1) : World)) := by
    have d : N p = (↑(ax 1) : World) := unwrap.symm_apply_eq.mpr e
    rw [← d]
    exact (N.continuous.comp OnePoint.continuous_coe).tendsto p
  filter_upwards [lim.eventually flat] with x q m
  apply q _ _ (g x)
  obtain ⟨z,hz,r⟩ := m
  change unwrap.symm (M x) ∈ _
  rwa [← r,unwrap.symm_apply_apply]

attribute [local instance] metric

theorem matched_tame {K : Knot} {H : ℕ → Sphere ≃ₜ Sphere} {B : ℕ → Set (Set Sphere)}
    (s : Cells.Shrinking (Turn.track K) circle H B) : IsTame K := by
  obtain ⟨M,g,_⟩ := s.matching
    ((Ray.knot_compact K).image OnePoint.continuous_coe).isClosed circle_closed
  obtain ⟨G,e,_⟩ := affine g
  exact HomeomorphicCircle.tame ⟨G,e⟩

end
end Tame.Double

end
