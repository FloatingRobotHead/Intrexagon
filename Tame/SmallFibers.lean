module

public import Tame.Continuation
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Continuation
open Set

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isTotallyDisconnected_of_image_fibers {S : Set X} {f : X → Y}
    (hf : ContinuousOn f S) (himage : IsTotallyDisconnected (f '' S))
    (hfib : ∀ y ∈ f '' S, IsTotallyDisconnected (S ∩ f ⁻¹' {y})) :
    IsTotallyDisconnected S := by
  intro T hTS hT x hx z hz
  have hpoint := himage (f '' T) (image_mono hTS) (hT.image f (hf.mono hTS))
  have hsub : T ⊆ S ∩ f ⁻¹' {f x} := fun t ht =>
    ⟨hTS ht, hpoint (mem_image_of_mem f ht) (mem_image_of_mem f hx)⟩
  exact hfib (f x) (mem_image_of_mem f (hTS hx)) T hsub hT hx hz

end Tame.Continuation

end
