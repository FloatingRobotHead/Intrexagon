module

public import LateFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)
    {m n k : ℕ} (E : PlaneEquation A.P) (rev : Bool)

def hitPoint (rev : Bool) (z : (A.test m n k).S) : Space :=
  K.curve (A.clock6 z (if rev then 5 else 2))

def allHits (rev : Bool) (m n k : ℕ) : Set Space :=
  (A.hitPoint (m := m) (n := n) (k := k) rev) ''
    {z | (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))}

theorem hitPoint_cont (m n k : ℕ) :
    Continuous (A.hitPoint (m := m) (n := n) (k := k) rev) :=
  K.continuous.comp ((continuous_apply _).comp
    ((timesOf_cont (A.test m n k).hw (A.test m n k).hs).comp continuous_subtype_val))

theorem hits_on {x : Space} (hx : x ∈ A.allHits rev m n k) (G : PlaneEquation A.P) :
    x ∈ range K.curve ∩ A.P := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨mem_range_self _,((A.pin.universal _ G).1 z hz).1 _⟩

end
end Tame.Ray.Box.ScaleArray

end
