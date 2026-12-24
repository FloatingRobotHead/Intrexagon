module
public import PLStrip
public import Ambient

@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial
noncomputable section

structure SquareFilling (a : T → R3) (U : Set R3) where
  d : Plane → R3
  cont : ContinuousOn d slab
  inj : InjOn d slab
  form : Formulas slab d
  edge : ∀ s, d (rim s) = a s
  inside : ∀ x : Plane, ‖x‖ < 1 → d x ∈ U

theorem SquareFilling.embedding {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    IsClosedEmbedding (slab.restrict D.d) := by
  have eq : slab = Metric.closedBall (0 : Plane) 1 := by
    ext x; simp [slab,Metric.mem_closedBall]
  letI : CompactSpace ↥slab := isCompact_iff_compactSpace.mp (by rw [eq]; exact isCompact_closedBall _ _)
  exact (continuousOn_iff_continuous_restrict.mp D.cont).isClosedEmbedding
    (fun x y h => Subtype.ext (D.inj x.property y.property h))

end
end WeakSakuma
end
