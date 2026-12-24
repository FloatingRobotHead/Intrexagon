module
public import BandSide
public import AffineLift

@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

namespace ThinBand

open unitInterval

def stretch (t : I) : I := σ (σ t * σ t)

theorem stretch_mono : StrictMono stretch := by
  intro a b h
  apply strictAnti_symm
  exact mul_self_lt_mul_self (σ b).property.1
    (show (σ b).val < (σ a).val from strictAnti_symm h)

theorem stretch_cont : Continuous stretch :=
  continuous_symm.comp (continuous_symm.mul continuous_symm)

abbrev mid := squeeze halfLevel

theorem half_pos : (0:I) < halfLevel := by change (0:ℝ) < 1/2; norm_num

theorem mid_emb : IsEmbedding mid := squeeze_emb half_pos

theorem mid_center : mid halfLevel = halfLevel := squeeze_center _

theorem stretch_top : stretch halfLevel = mid 1 := by
  apply Subtype.ext
  norm_num [mid,squeeze,stretch,halfLevel,coe_symm_eq]

theorem from_lower (t : I) : ∃ a : I, a ≤ halfLevel ∧ stretch a = mid t := by
  obtain ⟨a,i,e⟩ := intermediate_value_Icc half_pos.le stretch_cont.continuousOn
    (show mid t ∈ Icc (stretch 0) (stretch halfLevel) from
      ⟨by simp [stretch],stretch_top.symm ▸ (squeeze_strict half_pos).monotone
        (show t ≤ (1:I) from le_top)⟩)
  exact ⟨a,i.2,e⟩

variable {γ : T → StandardDisk} {b : T × I → StandardDisk}
    {d : StandardDisk → StandardDisk}

theorem directed (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (ed : IsEmbedding d) (bd : ∀ s, d (diskBoundary s) = γ s)
    (off : ∀ s t, t < halfLevel → b (s,t) ∉ range d) :
    ∃ B : OneBand γ, ∀ s t, B.band (s,t) = b (s,mid t) := by
  have front (p : T × I) (m : b p ∉ interior (range b)) : Prod.map id stretch p = p := by
    refine Prod.ext rfl (show stretch p.2 = p.2 from ?_)
    by_cases z : p.2 = 0
    · simp [z,stretch]
    by_cases o : p.2 = 1
    · simp [o,stretch]
    exact (m (interior_maximal (image_subset_range b _) (band_open eb)
      ⟨p,⟨unitInterval.pos_iff_ne_zero.mpr z,unitInterval.lt_one_iff_ne_one.mpr o⟩,rfl⟩)).elim
  obtain ⟨G,eG,onBand,_⟩ := BoundaryPush.extend_box eb (continuous_id.prodMap stretch_cont)
    (Injective.prodMap injective_id stretch_mono.injective) front
  have move (s t) : G (b (s,t)) = b (s,stretch t) := onBand (s,t)
  let A : T × I → StandardDisk := b ∘ Prod.map id mid
  have eA : IsEmbedding A := eb.comp (IsEmbedding.id.prodMap mid_emb)
  have cA : range (fun s => A (s,halfLevel)) = range γ := by
    change range (fun s => b (s,mid halfLevel)) = _
    rw [mid_center,center]
  have seam : range (fun s => A (s,1)) = range ((G ∘ d) ∘ diskBoundary) := by
    have eq : (fun s => A (s,1)) = G ∘ (fun s => b (s,halfLevel)) := by
      funext s
      change b (s,mid 1) = G (b (s,halfLevel))
      rw [move,stretch_top]
    rw [eq,range_comp,center,comp_assoc,range_comp,show d ∘ diskBoundary = γ from funext bd]
  have clean (z : StandardDisk) (hz : ‖z.val‖ < 1) : (G ∘ d) z ∉ range A := by
    rintro ⟨⟨s,t⟩,he⟩
    obtain ⟨a,le,ha⟩ := from_lower t
    have eq : b (s,a) = d z := by
      apply eG.injective
      rw [move,ha]
      exact he
    rcases le.eq_or_lt with rfl|lt
    · have h : d z ∈ range γ := center ▸ (show d z ∈ range (fun s => b (s,halfLevel)) from ⟨s,eq⟩)
      obtain ⟨u,hu⟩ := h
      exact no_edge hz u (ed.injective ((bd u).trans hu))
    exact off s a lt ⟨z,eq.symm⟩
  have outer (s : T) : diskBoundary s ∉ range (fun t => A (t,0)) := by
    rintro ⟨u,h⟩
    have pos : 0 < mid 0 := by
      rw [← Subtype.coe_lt_coe]
      norm_num [mid,squeeze,halfLevel]
    exact band_inside eb u pos (squeeze_strict half_pos zero_lt_one |>.trans_le le_top) s h
  exact ⟨OneBand.attach A eA cA (G ∘ d) (eG.isEmbedding.comp ed) seam clean outer,fun _ _ => rfl⟩

end ThinBand

end
end WeakSakuma
end
