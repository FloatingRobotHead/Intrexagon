module

public import ArcAxes
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Tactic.Choose

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Directions
open Set TopologicalSpace
noncomputable section

theorem common_time {U : Set ℝ} {ι : Type*} [Countable ι]
    (oU : IsOpen U) (neU : U.Nonempty) (P : ι → ℝ → Prop)
    (op : ∀ i, IsOpen {a : U | P i a})
    (hit : ∀ i, ∀ W ⊆ U, IsOpen W → W.Nonempty → ∃ t ∈ W, P i t) :
    ∃ A ∈ U, ∀ i, P i A := by
  let : BaireSpace U := oU.baireSpace
  let : Nonempty U := neU.to_subtype
  have de (i : ι) : Dense {a : U | P i a} := by
    apply dense_iff_inter_open.mpr
    intro W oW nW
    obtain ⟨_,⟨a,ha,rfl⟩,g⟩ := hit i (Subtype.val '' W)
      (by rintro _ ⟨x, _, rfl⟩; exact x.property) (oU.isOpenMap_subtype_val W oW) (nW.image _)
    exact ⟨a,ha,g⟩
  obtain ⟨a,ha⟩ := (dense_iInter_of_isOpen op de).nonempty
  exact ⟨a,a.property,mem_iInter.mp ha⟩

end
end Tame.Directions

end
