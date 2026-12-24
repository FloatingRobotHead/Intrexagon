module

public import Piercing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
theorem TrefoilHexagon.rotate {v : Fin 6 → Space} (h : TrefoilHexagon v) (k : Fin 6) :
    TrefoilHexagon (fun i => v (i+k)) := by
  let φ := (Equiv.addRight k).prodCongr (Equiv.refl EdgeTime)
  have e : polygonMap (fun i => v (i+k)) = polygonMap v ∘ φ := by
    funext p; simp [polygonMap,φ,add_right_comm]
  unfold TrefoilHexagon
  rw [e,φ.surjective.range_comp]
  exact ⟨h.1.comp φ.injective,h.2⟩

end Tame

end
