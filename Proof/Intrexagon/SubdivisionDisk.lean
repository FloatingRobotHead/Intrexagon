module

public import Intrexagon.Satellite
public import Intrexagon.WallDisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Function Topology WeakSakuma WeakSakuma.Radial
noncomputable section
variable {K : Knot} {e : OnePoint Space ≃ₜ OnePoint R3} {F : Domain → R3}

theorem Carrier.disk_of_uncertified (C : Carrier K e (OnePoint.some ∘ F)) (w : Wall F)
    (no : ¬ Minor.HasCertificate K) :
    ∃ m : ℤ, Nonempty (SlopeSquare F m) ∧
      Spans (slope (e.symm ∘ OnePoint.some ∘ F) m) ((e.symm ∘ OnePoint.some ∘ F) '' Tube)ᶜ := by
  have c : Continuous F :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr C.continuous
  have i : InjOn F DoubleTube := fun _ a _ b eq => C.injective a b (congrArg OnePoint.some eq)
  have o : IsOpen (F '' OpenDouble) := by
    have q := C.interior
    rw [image_comp] at q
    simpa only [OnePoint.coe_injective.preimage_image] using q.preimage OnePoint.continuous_coe
  obtain ⟨m,⟨d⟩⟩ := w.disk c i o (C.total_of_uncertified no)
  obtain ⟨g,emb,bd,int⟩ := d.spans
  let j := e.symm ∘ (OnePoint.some : R3 → OnePoint R3)
  have ej : IsEmbedding j := e.symm.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  refine ⟨m,⟨d⟩,j ∘ g,(ej.continuous.comp emb.continuous).isClosedEmbedding
    (ej.injective.comp emb.injective),fun s => congrArg j (bd s),?_⟩
  rintro z hz ⟨x,hx,eq⟩
  exact int z hz ⟨x,hx,ej.injective eq⟩

theorem Carrier.exterior_disk (C : Carrier K e (OnePoint.some ∘ F)) (w : Wall F)
    (no : ¬ HasTrefoilHexagon K) :
    ∃ m : ℤ, Nonempty (SlopeSquare F m) ∧
      Spans (slope (e.symm ∘ OnePoint.some ∘ F) m) ((e.symm ∘ OnePoint.some ∘ F) '' Tube)ᶜ :=
  C.disk_of_uncertified w (fun h => no h.inscribed)

end
end Tame

end
