module

public import ConeColumns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev Station (K : Knot) := ↥(Icc (0 : ℝ) (lastStation K))

def stationOf (i : Bool) (z : D.S) : Station K :=
  ⟨D.value i z.val,by
    obtain ⟨_,_,_,r,s,_⟩ := z.property
    cases i
    · exact r
    · exact s⟩

def Universal (b : D.B) (P : Set Space) (A : PlaneEquation P) : Prop :=
  (∀ z : D.S, D.base z ∈ connectedComponent b →
    (∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P) ∧
    SparseSix K (timesOf D.hw D.hs z.val) P) ∧
  ∀ g : Bool → ↥(connectedComponent b) × Station K → ℝ, (∀ i, Continuous (g i)) →
    ∃ z : D.S, ∃ hb : D.base z ∈ connectedComponent b,
      D.cone A.H A.d z.val (g false (⟨D.base z,hb⟩,D.stationOf false z),
                            g true (⟨D.base z,hb⟩,D.stationOf true z))

end
end Tame.Ray.Box.ConeTest

end
