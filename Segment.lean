module

public import Ball

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Tame
open Set Hull Filter Topology
theorem second_hull_segment (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ segment ℝ P Q ⊆ secondHull K := by
  obtain ⟨x,hx⟩ := Solid.solid_second_hull A K kn
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨y,ne,hy⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {x}ᶜ (Metric.ball_mem_nhds x p))
  exact ⟨y,x,ne,((convex_ball x r).segment_subset hy (Metric.mem_ball_self p)).trans h⟩
end Tame

end
