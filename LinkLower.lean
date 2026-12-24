module
public import InducedFaces

@[expose] public section
namespace WeakSakuma.Terminal
open Set Function Module
noncomputable section

namespace Numbered
variable {I X : Type} {W : I → Set X} (N : Numbered W)

theorem link_chi (ne : ∀ i, (W i).Nonempty) :
    (Nat.card (Overlap W 1) : ℤ) - Nat.card (Overlap W 2) + Nat.card (Overlap W 3) = N.sk.chi := by
  let g : I → Overlap W 1 := fun i =>
    ⟨{i},Finset.card_singleton _,by
      obtain ⟨x,hx⟩ := ne i
      exact ⟨x,by simpa using hx⟩⟩
  have bij : Bijective g := by
    refine ⟨fun _ _ e => Finset.singleton_injective (congrArg Subtype.val e),?_⟩
    intro a
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp a.property.1
    exact ⟨i,Subtype.ext hi.symm⟩
  rw [← Nat.card_congr (N.v.trans (Equiv.ofBijective g bij)),← Nat.card_congr N.E,
    ← Nat.card_congr N.T,Nat.card_fin,Nat.card_fin,Nat.card_fin]
  rfl

end Numbered

end
end WeakSakuma.Terminal
end
