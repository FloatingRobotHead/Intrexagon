module

public import Intrexagon.BrownGerm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {a b : Y}
variable [CompactSpace X] [T2Space X] [T2Space Y]

theorem DoubleMap.lift (d : DoubleMap f a b) (H : Y ≃ₜ Y)
    (u : ∀ᶠ y in 𝓝 a, H y = y) (v : ∀ᶠ y in 𝓝 b, H y = y) :
    ∃ L : X ≃ₜ X, ∀ x, f (L x) = H (f x) := by

  let S := {z | ∀ᶠ t in 𝓝 z, H t = t}
  have fixed {z} (hz : H z ∈ S) : H z = z :=
    H.injective ((show ∀ᶠ t in 𝓝 (H z), H t = t from hz).self_of_nhds)
  let s : Shift f H S := {
    onto := d.onto
    cont := d.cont
    closed := d.cont.isClosedMap
    single := fun z hz => d.single z (fun e => hz (e.symm ▸ u)) (fun e => hz (e.symm ▸ v))
    model := fun _ => Homeomorph.refl X
    match_fiber := fun z m x => by rw [fixed m]; rfl
    near := by
      intro z m
      rw [fixed m] at m
      filter_upwards [show ∀ᶠ t in 𝓝 z, H t = t from m] with t e
      exact ⟨fun _ => rfl,fun _ h => h.trans e.symm⟩ }
  have i : Injective s.up := by
    intro x y e
    apply s.only e
    intro h
    rwa [show H (f x) = f x from (show ∀ᶠ t in 𝓝 (f x), H t = t from h).self_of_nhds]
  have c : Continuous (Equiv.ofBijective s.up ⟨i,s.onto_up⟩) := s.cont_up
  exact ⟨c.homeoOfEquivCompactToT2,s.above⟩

end
end Tame.Brown

end
