module

public import Tame.Departure

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift
open Model
noncomputable section
variable {p b d : ℝ} {v w : Point}

theorem of_invertible_image (K : Knot) (model : ModelCertificate p v w)
    (t : Fin 6 → ℝ) (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (e : Space ≃ᵃ[ℝ] Space)
    (hit : ∀ i, e (modelSpaceVertex p v w (cyclicIndex i)) = K.curve (t i)) :
    Minor.HasCertificate K := by
  unfold ModelCertificate at model
  have type : Minor.Certified (K.curve ∘ t) := by
    simpa only [Function.comp_def,hit] using model.affine e
  exact Minor.of_cyclic K t ord width type

end
end Tame.Lift

end
