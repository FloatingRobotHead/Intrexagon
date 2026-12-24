module
public import Mesh

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Tower Function Radial
noncomputable section

structure TriangleMap (f : StandardDisk → R3) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ 3
  coord : StandardDisk ≃ₜ ↥K.points
  v : V → R3
  linear : ∀ z, f z = affine v (coord z)

attribute [instance] TriangleMap.finite

end
end WeakSakuma.Position
end
