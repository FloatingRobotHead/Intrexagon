module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Piecewise
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Topology
noncomputable section
local notation "𝕋" => AddCircle (1:ℝ)
variable {X : Type*} [TopologicalSpace X] {a b : X}

variable [LocallyPathConnectedSpace X]

theorem frontier_reached {U : Set X} (o : IsOpen U) (a : X) :
    frontier (pathComponentIn U a) ⊆ Uᶜ := by
  intro x hx hxU
  have nx : x ∉ pathComponentIn U a := by
    simpa only [(o.pathComponentIn a).interior_eq] using! hx.2
  obtain ⟨y,hy,hya⟩ := mem_closure_iff.mp hx.1 _ (o.pathComponentIn x)
    (mem_pathComponentIn_self hxU)
  exact nx ((show JoinedIn U a y from hya).trans (show JoinedIn U x y from hy).symm)

end
end Tame

end
