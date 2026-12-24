module

public import Intrexagon.PolyJordan
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

theorem project_segment {x y : R3} (L : R3 →ₗ[ℝ] ℝ)
    (b : ∀ z ∈ segment ℝ x y, ‖z‖ = L z) (m : 0 ∉ segment ℝ x y) :
    NormedSpace.normalize '' segment ℝ x y = segment ℝ (NormedSpace.normalize x) (NormedSpace.normalize y) := by
  have forward : NormedSpace.normalize '' segment ℝ x y ⊆
      segment ℝ (NormedSpace.normalize x) (NormedSpace.normalize y) := by
    rintro z ⟨w,hw,rfl⟩
    have h : 0 < ‖w‖ := norm_pos_iff.mpr (fun e => m (e ▸ hw))
    have e := b w hw
    obtain ⟨a,c,u,v,t,rfl⟩ := hw
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← b _ (left_mem_segment ℝ x y),
      ← b _ (right_mem_segment ℝ x y)] at e
    let r := ‖a • x + c • y‖
    have j : 0 < r⁻¹ := inv_pos.mpr h
    refine ⟨r⁻¹*(a*‖x‖),r⁻¹*(c*‖y‖),by positivity,by positivity,?_,?_⟩
    · rw [← mul_add,← e]; exact inv_mul_cancel₀ h.ne'
    rw [mul_smul,mul_smul,mul_smul,mul_smul,norm_smul_normalize,norm_smul_normalize,← smul_add]
    rfl
  refine Subset.antisymm forward ?_
  have l := mem_image_of_mem NormedSpace.normalize (left_mem_segment ℝ x y)
  have r := mem_image_of_mem NormedSpace.normalize (right_mem_segment ℝ x y)
  by_cases e : NormedSpace.normalize y = NormedSpace.normalize x
  · rw [e,segment_same]; exact singleton_subset_iff.mpr l
  have ct : ContinuousOn NormedSpace.normalize (segment ℝ x y) :=
    (continuousOn_id.norm.inv₀ (fun z hz => norm_ne_zero_iff.mpr (fun h => m (h ▸ hz)))).smul
      continuousOn_id
  apply segment_of_line_component ((convex_segment _ _).isPreconnected.image _ ct)
    (P := NormedSpace.normalize x) (sub_ne_zero.mpr e) _ l r
  intro w hw
  have u := forward hw
  rw [segment_eq_image'] at u
  obtain ⟨z,_,rfl⟩ := u
  exact Submodule.mem_span_singleton.mpr ⟨z,(add_sub_cancel_left _ _).symm⟩

theorem subsegment {S : Set R3} (p : Convex ℝ S) (c : IsClosed S)
    (x y : R3) (m : (segment ℝ x y ∩ S).Nonempty) :
    ∃ z w, segment ℝ x y ∩ S = segment ℝ z w := by
  let l : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap x y
  let T := Icc 0 1 ∩ l ⁻¹' S
  have cv : Convex ℝ T := (convex_Icc 0 1).inter (p.affine_preimage l)
  have cp : IsCompact T := isCompact_Icc.inter_right (c.preimage l.continuous_of_finiteDimensional)
  have eq : segment ℝ x y ∩ S = l '' T := by
    rw [segment_eq_image_lineMap]
    exact (image_inter_preimage l _ _).symm
  rw [eq] at m ⊢
  have ne := m.of_image
  obtain ⟨s,lo⟩ := cp.exists_isLeast ne
  obtain ⟨t,hi⟩ := cp.exists_isGreatest ne
  have int : T = segment ℝ s t := by
    refine Subset.antisymm ?_ (cv.segment_subset lo.1 hi.1)
    rw [segment_eq_Icc (lo.2 hi.1)]
    exact fun _ h => ⟨lo.2 h,hi.2 h⟩
  rw [int,image_segment]
  exact ⟨_,_,rfl⟩

def normFace (L : R3 →ₗ[ℝ] ℝ) := {x | ‖x‖ ≤ L x}

theorem face_project {x y : R3} (L : R3 →ₗ[ℝ] ℝ) (h : ∀ z, L z ≤ ‖z‖)
    (m : 0 ∉ segment ℝ x y) : Polygonal (NormedSpace.normalize '' (segment ℝ x y ∩ normFace L)) := by
  have c : IsClosed (normFace L) := isClosed_le continuous_norm L.continuous_of_finiteDimensional
  have p : Convex ℝ (normFace L) := by
    intro v hv w hw a b ha hb _
    change ‖a • v + b • w‖ ≤ L _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)
  rcases (segment ℝ x y ∩ normFace L).eq_empty_or_nonempty with e|e
  · rw [e,image_empty]; exact Polygonal.empty
  obtain ⟨z,w,r⟩ := subsegment p c x y e
  rw [r,project_segment L (fun t k => le_antisymm (show t ∈ segment ℝ x y ∩ normFace L
    from r.symm ▸ k).2 (h t)) (fun u => m (show 0 ∈ segment ℝ x y ∩ normFace L from r.symm ▸ u).1)]
  exact Polygonal.segment _ _

end
end Tame.Poly

end
