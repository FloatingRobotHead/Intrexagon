module
public import NoLines
public import ChartPatch

@[expose] public section
namespace WeakSakuma
open Set Topology Filter Radial Metric
noncomputable section

private theorem open_dense_patches {X : Type} [TopologicalSpace X] {A G : Set X}
    (op : IsOpen A) (conn : IsPreconnected A) (dense : Dense G)
    (patch : ∀ x ∈ A, ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ (A ∩ G))) :
    IsPreconnected (A ∩ G) := by
  intro U V u v cover meetU meetV
  have closedCover : A ⊆ closure (A ∩ G ∩ U) ∪ closure (A ∩ G ∩ V) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left cover]
    intro x hx
    apply mem_closure_iff_nhds.mpr
    intro W hw
    obtain ⟨y,hg,hy,ha⟩ := dense.inter_nhds_nonempty (inter_mem hw (op.mem_nhds hx))
    exact ⟨y,hy,ha,hg⟩
  have hit (T : Set X) (h : (A ∩ G ∩ T).Nonempty) :
      (A ∩ closure (A ∩ G ∩ T)).Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx.1.1,subset_closure hx⟩
  obtain ⟨x,hx,hU,hV⟩ := isPreconnected_closed_iff.mp conn _ _ isClosed_closure
    isClosed_closure closedCover (hit _ meetU) (hit _ meetV)
  obtain ⟨W,hw,c⟩ := patch x hx
  have near (T : Set X) (h : x ∈ closure (A ∩ G ∩ T)) :
      (W ∩ (A ∩ G) ∩ T).Nonempty := by
    obtain ⟨y,hy,hg,ht⟩ := mem_closure_iff_nhds.mp h W hw
    exact ⟨y,⟨hy,hg⟩,ht⟩
  obtain ⟨y,⟨_,hg⟩,h⟩ := c U V u v (inter_subset_right.trans cover) (near _ hU) (near _ hV)
  exact ⟨y,hg,h⟩

theorem vertex_slice {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    {x : X} {G : Set X} (e : OpenPartialHomeomorph X Y) (src : x ∈ e.source) (T : Set Y)
    (reg : ∀ᶠ y in 𝓝 x, y ∈ G ↔ e y ∈ T)
    (conn : ∀ r : ℝ, 0 < r → IsPreconnected (ball (e x) r ∩ T)) :
    ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ G) := by
  obtain ⟨r,hr,sub,near,reg'⟩ := chart_ball e src (show {y | y ∈ G ↔ e y ∈ T} ∈ 𝓝 x from reg)
  refine ⟨_,near,?_⟩
  have eq : ball (e x) r ∩ e.symm ⁻¹' G = ball (e x) r ∩ T := by
    ext y
    apply and_congr_right
    intro hy
    have h : e.symm y ∈ G ↔ e (e.symm y) ∈ T := reg' (mem_image_of_mem _ hy)
    rwa [e.right_inv (sub hy)] at h
  rw [← image_inter_preimage,eq]
  exact (conn r hr).image e.symm (e.continuousOn_symm.mono (inter_subset_left.trans sub))

namespace Presentation.Rise
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
    (H : P.Rise f)

theorem interior_dense (charts : HasBoundaryCharts H.interiorSetᶜ) : Dense H.interiorSet :=
  fun _ => mem_closure_iff_nhds.mpr fun _ h => H.interior_near charts h

theorem interior_lines_dense {I : Type} [Fintype I] (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (a b : I → R3) : Dense {x : H.B.X | x ∈ H.interiorSet ∧
      ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i} := by
  apply dense_iff_inter_open.mpr
  intro U op ne
  obtain ⟨x,hx,xi⟩ := (H.interior_dense charts).inter_open_nonempty U op ne
  have near := H.projection_open cf xi
    (inter_mem (op.mem_nhds hx) ((H.interior_open cf).mem_nhds xi))
  obtain ⟨_,⟨y,⟨u,h⟩,rfl⟩,free⟩ := mem_closure_iff_nhds.mp (lines_dense a b _) _ near
  exact ⟨y,u,h,free⟩

theorem interior_slice (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    {A : Set H.B.X} {x : H.B.X} (ha : A ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ (A ∩ H.interiorSet)) := by
  by_cases hx : x ∈ H.interiorSet
  · obtain ⟨e,src,_⟩ := P.local_projection cf H.r.q x hx
    apply vertex_slice e src univ
    · filter_upwards [ha,(H.interior_open cf).mem_nhds hx] with y ay hy
      exact iff_of_true ⟨ay,hy⟩ (mem_univ _)
    intro r _
    rw [inter_univ]
    exact (convex_ball _ _).isPreconnected
  obtain ⟨e,src,base⟩ := charts x hx
  apply vertex_slice e src {y | 0 < y.val.2} _ (fun r _ => Frontier.Sector.cap_preconnected _ r)
  filter_upwards [ha,e.open_source.mem_nhds src] with y ay hy
  have h : y ∉ H.interiorSet ↔ (e y).val.2 = 0 := base y hy
  exact ⟨fun a => lt_of_le_of_ne (e y).property (fun p => h.mpr p.symm a.2),
    fun p => ⟨ay,Classical.byContradiction (fun a => (show 0 < (e y).val.2 from p).ne' (h.mp a))⟩⟩

private theorem patch_interior (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    {A : Set H.B.X} (op : IsOpen A) (conn : IsPreconnected A) :
    IsPreconnected (A ∩ H.interiorSet) := by
  apply open_dense_patches op conn (H.interior_dense charts)
  intro x ha
  exact H.interior_slice cf charts (op.mem_nhds ha)

theorem patch_lines {I : Type} [Fintype I] (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) {A : Set H.B.X}
    (op : IsOpen A) (conn : IsPreconnected A) (a b : I → R3) :
    IsPreconnected (A ∩ {x : H.B.X | x ∈ H.interiorSet ∧
      ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i}) := by
  let G := {x : H.B.X | x ∈ H.interiorSet ∧
    ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i}
  have eq : A ∩ G = (A ∩ H.interiorSet) ∩ G :=
    Set.ext fun x => ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [eq]
  have opened := op.inter (H.interior_open cf)
  apply open_dense_patches opened (H.patch_interior cf charts op conn)
    (H.interior_lines_dense cf charts a b)
  intro x hx
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx.2
  apply vertex_slice e src {z | ¬ ∃ i : I, ∃ t : ℝ, z = a i + t • b i} _
    (fun r hr => no_lines a b _ hr)
  filter_upwards [opened.mem_nhds hx] with y hy
  have h : P.e (H.r.q y) = e y := congrFun eq y
  change y ∈ A ∩ H.interiorSet ∧ y ∈ H.interiorSet ∧ (¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q y) = a i + t • b i) ↔ (¬ ∃ i : I, ∃ t : ℝ, e y = a i + t • b i)
  rw [h,and_iff_right hy,and_iff_right hy.2]

end Presentation.Rise
end
end WeakSakuma
end
