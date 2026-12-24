module
public import FaceChain
public import FaceBoundary
public import SimpleCycle
public import Triangulate

@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Radial Metric
noncomputable section

theorem chart_ball {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    {p : X} (e : OpenPartialHomeomorph X Y) (src : p ∈ e.source)
    {U : Set X} (u : U ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ ball (e p) r ⊆ e.target ∧
      e.symm '' ball (e p) r ∈ 𝓝 p ∧ e.symm '' ball (e p) r ⊆ U := by
  have h := e.image_mem_nhds src (inter_mem (e.open_source.mem_nhds src) u)
  rw [e.image_source_inter_eq'] at h
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  have near := e.symm.image_mem_nhds (e.map_source src) (ball_mem_nhds _ hr)
  rw [e.left_inv src] at near
  exact ⟨r,hr,sub.trans inter_subset_left,near,image_subset_iff.mpr (sub.trans inter_subset_right)⟩

theorem puncture_patch {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    (e : OpenPartialHomeomorph X Y) (p : X) (src : p ∈ e.source)
    (U : Set X) (u : U ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ ∃ r : ℝ, 0 < r ∧
      Nonempty (↥(ball (e p) r \ {e p}) ≃ₜ ↥(W \ {p})) := by
  obtain ⟨r,hr,sub,near,small⟩ := chart_ball e src u
  refine ⟨_,near,small,r,hr,⟨e.symm.homeomorphOfImageSubsetSource (sdiff_subset.trans sub) ?_⟩⟩
  rw [(e.symm.injOn.mono sub).image_sdiff_subset (singleton_subset_iff.mpr (mem_ball_self hr)),
    image_singleton,e.left_inv src]

namespace Presentation.Rise
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
  (H : P.Rise f)

theorem interior_near (charts : HasBoundaryCharts H.interiorSetᶜ)
    {x : H.B.X} {U : Set H.B.X} (u : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ∈ H.interiorSet := by
  by_cases inside : x ∈ H.interiorSet
  · exact ⟨x,mem_of_mem_nhds u,inside⟩
  obtain ⟨e,src,base⟩ := charts x inside
  have clos := Frontier.Sector.closure_cap (e x) 1 (mem_ball_self one_pos)
  obtain ⟨_,⟨y,⟨hy,yu⟩,rfl⟩,_,pos⟩ := mem_closure_iff_nhds.mp clos _
    (e.image_mem_nhds src (inter_mem (e.open_source.mem_nhds src) u))
  exact ⟨y,yu,by_contra fun bad => (show 0 < (e y).val.2 from pos).ne' ((base y hy).mp bad)⟩

theorem projection_open (cf : Continuous F) {x : H.B.X} (hx : x ∈ H.interiorSet)
    {U : Set H.B.X} (u : U ∈ 𝓝 x) :
    (P.e ∘ H.r.q) '' U ∈ 𝓝 ((P.e ∘ H.r.q) x) := by
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx
  rw [eq]
  exact e.image_mem_nhds src u

end Presentation.Rise
end
end WeakSakuma
end
