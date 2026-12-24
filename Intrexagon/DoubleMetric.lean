module

public import Intrexagon.Outer
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Double
open Set Function Topology Filter Metric WeakSakuma.Puncture
open scoped OnePoint
noncomputable section
open TopologicalSpace

abbrev Sphere := OnePoint Space

def charts (b : Bool) : Space → Sphere :=
  if b then involution 0 ∘ OnePoint.some else OnePoint.some

theorem charts_open (b : Bool) : IsOpenEmbedding (charts b) := by
  cases b
  · exact OnePoint.isOpenEmbedding_coe
  exact (involution 0).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

theorem metrizable : MetrizableSpace Sphere := by
  have : ∀ b : Bool, SecondCountableTopology ↥(range (charts b)) :=
    fun b => (charts_open b).isEmbedding.toHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology Sphere := by
    apply secondCountableTopology_of_countable_cover (fun b => (charts_open b).isOpen_range)
    apply eq_univ_of_forall
    intro x
    induction x using OnePoint.rec with
    | infty => exact mem_iUnion.mpr ⟨true,0,swap_self 0⟩
    | coe x => exact mem_iUnion.mpr ⟨false,x,rfl⟩
  exact metrizableSpace_of_t3_secondCountable _

@[instance_reducible] def metric : MetricSpace Sphere := @metrizableSpaceMetric Sphere _ metrizable

theorem restrict {H : Sphere ≃ₜ Sphere} (h : H ∞ = ∞) :
    ∃ G : Space ≃ₜ Space, ∀ x : Space, H x = (G x : Sphere) := by
  let R := range (OnePoint.some : Space → Sphere)
  have m : ∀ x, x ∈ R ↔ H x ∈ R := by
    intro x
    simp only [R,← OnePoint.compl_infty,mem_compl_iff,mem_singleton_iff]
    exact not_congr (H.injective.eq_iff' h).symm
  let G : Space ≃ₜ ↥R := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
  refine ⟨G.trans ((H.subtype m).trans G.symm),fun x => ?_⟩
  exact (congrArg Subtype.val (G.apply_symm_apply ((H.subtype m) (G x)))).symm

end
end Tame.Double

end
