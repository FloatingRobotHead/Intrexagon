module

public import Intrexagon.Certificate
public import Intrexagon.Carrier
public import Intrexagon.Escape
public import GeometryIntrexagon

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Function Topology WeakSakuma WeakSakuma.Radial Ray.Box
noncomputable section
variable {K : Knot}

theorem Carrier.total_of_uncertified {X : Type} [TopologicalSpace X] [T2Space X]
    {F : Domain → X} {e : OnePoint Space ≃ₜ X}
    (C : Carrier K e F) (absent : ¬ Minor.HasCertificate K) : TotalOne F := by
  obtain ⟨ρ,pos,small,near⟩ := C.radius
  apply C.total_of_escapes near
  by_contra no
  exact absent (certificate_of_hits (hits_of_no_escapes pos small no))

theorem Carrier.total_of_absent {X : Type} [TopologicalSpace X] [T2Space X]
    {F : Domain → X} {e : OnePoint Space ≃ₜ X}
    (C : Carrier K e F) (absent : ¬ HasTrefoilHexagon K) : TotalOne F :=
  C.total_of_uncertified (fun h => absent h.inscribed)

end
end Tame

end
