module
public import PlanarOpen
public import RegularPoint
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter Module
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : StandardDisk → E} {p : AffineSubspace ℝ E}

private theorem plane_projection (hp : finrank ℝ p.direction ≤ 2) :
    ∃ g : E →ₗ[ℝ] (ℝ × ℝ), InjOn g p := by
  have le : finrank ℝ p.direction ≤ finrank ℝ (ℝ × ℝ) := by simpa [finrank_prod] using hp
  obtain ⟨f,inj⟩ := finrank_le_iff_exists_linearMap.mp le
  obtain ⟨g,he⟩ := f.exists_extend
  refine ⟨g,fun x hx y hy h => ?_⟩
  let v : p.direction := ⟨x - y,AffineSubspace.vsub_mem_direction hx hy⟩
  have z : f v = f 0 := by
    rw [← he,map_zero]
    change g (x-y) = 0
    rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val (inj z))

theorem disk_in_plane (ed : IsEmbedding d) {z : StandardDisk} (hz : ‖z.val‖ < 1)
    (hp : finrank ℝ p.direction ≤ 2) (localP : ∀ᶠ w in 𝓝 z, d w ∈ p) :
    2 ≤ finrank ℝ p.direction ∧ range d ∈ 𝓝[(p : Set E)] (d z) := by
  obtain ⟨g,ig⟩ := plane_projection hp
  let U := d ⁻¹' (p : Set E)
  have u : U ∈ 𝓝 z := localP
  have mem : d z ∈ p := (show z ∈ U from mem_of_mem_nhds u)
  have cg := g.continuous_of_finiteDimensional
  have op := plane_image u hz (cg.comp ed.continuous)
    (fun a ha b hb e => ed.injective (ig ha hb e))
  constructor
  · have whole : p.map g.toAffineMap = ⊤ := by
      apply top_unique
      rw [← isOpen_interior.affineSpan_eq_top ⟨_,mem_interior_iff_mem_nhds.mpr op⟩]
      apply affineSpan_le.mpr
      intro x hx
      obtain ⟨w,hw,rfl⟩ := interior_subset hx
      exact AffineSubspace.mem_map.mpr ⟨d w,hw,rfl⟩
    have dim : finrank ℝ (p.map g.toAffineMap).direction ≤ finrank ℝ p.direction := by
      rw [AffineSubspace.map_direction]
      exact Submodule.finrank_map_le _ _
    rw [whole,AffineSubspace.direction_top,finrank_top] at dim
    simpa [finrank_prod] using dim
  · refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨g ⁻¹' ((g ∘ d) '' U),cg.continuousAt.preimage_mem_nhds op,?_⟩
    rintro x ⟨⟨w,hw,e⟩,hx⟩
    exact ⟨w,ig hw hx e⟩

end
end WeakSakuma
end
