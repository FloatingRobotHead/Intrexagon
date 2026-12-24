module
public import ArrLinks
public import MarkedComplex
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R}

structure Presentation.Adapted (P : Presentation F R) (m : ℤ) : Prop where
  affine : ∃ v : P.V → R3, ∀ x, P.e x = ∑ i, x.val i • v i
  links : Frontier.EdgeLinks P.K P.openPartᶜ
  graph : ∃ W : Set P.V, ∀ x, P.e x ∈ range (slope F m) ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  small : ∀ x, P.e x ∈ range (slope F m) → ({i | x.val i ≠ 0} : Set P.V).ncard ≤ 2

theorem Presentation.Adapted.faces (ad : P.Adapted m) (x y : ↥P.K.points)
    (p : P.e x ∈ range (slope F m)) (sub : ∀ v, x.val v = 0 → y.val v = 0) :
    P.e y ∈ range (slope F m) := by
  obtain ⟨_,g⟩ := ad.graph
  exact (g y).mpr (fun v hv => (g x).mp p v (mt (sub v) hv))

namespace Presentation.Rise
variable (H : P.Rise f)

theorem atlas (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (big : F '' Tube ⊆ Metric.ball (0:R3) R)
    (ad : P.Adapted m) : HasBoundaryCharts H.interiorSetᶜ :=
  H.L.boundary_charts H.last.full H.last.tracks H.r
    (StarGraph.large_coordinate H.L.pos (by norm_num) P.dim)
    (P.boundary_charts cf hi ho big) ad.links.charts

end Presentation.Rise

end
end WeakSakuma
end
