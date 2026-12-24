module

public import Intrexagon.BankCut
public import Intrexagon.PolyBall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}
open WeakSakuma WeakSakuma.Puncture Poly
open scoped OnePoint

theorem LocalSide.image {f : X → Y} (h : LocalSide U x) (e : IsOpenEmbedding f) :
    LocalSide (f '' U) (f x) := by
  intro W m
  obtain ⟨D,b,c,k⟩ := h _ (show f ⁻¹' W ∈ 𝓝 x from e.continuous.tendsto x m)
  obtain ⟨L,i,q⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp k
  refine ⟨f '' D,subset_inter (image_subset_iff.mpr (b.trans inter_subset_left))
    (image_mono (b.trans inter_subset_right)),c.image _ e.continuous.continuousOn,
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_,e.isOpenMap.image_mem_nhds i,?_⟩⟩
  rw [← image_inter e.injective]
  exact image_mono q

theorem Bank.image (p : Bank S U) (e : X ≃ₜ Y) : Bank (e '' S) (e '' U) := by
  refine ⟨e.isOpenMap _ p.opened,p.connected.image _ e.continuous.continuousOn,?_,?_⟩
  · rw [← e.image_closure,p.edge,image_union]
  rintro _ ⟨z,m,rfl⟩
  exact (p.near z m).image e.isOpenEmbedding

theorem Split.image (p : Split S U V) (e : X ≃ₜ Y) : Split (e '' S) (e '' U) (e '' V) :=
  ⟨p.left.image e,p.right.image e,disjoint_image_of_injective e.injective p.sep,
    by rw [← e.image_compl,p.cover,image_union]⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
abbrev rimAt (x : E) (r : ℝ) := OnePoint.some '' sphere x r
abbrev capAt (x : E) (r : ℝ) := OnePoint.some '' ball x r
abbrev farAt (x : E) (r : ℝ) := (OnePoint.some '' closedBall x r)ᶜ

theorem bank_ball (x : E) {r : ℝ} (i : 0 < r) : Bank (rimAt x r) (capAt x r) := by
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball,
    (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn,?_,?_⟩
  · have h : ball x r ∪ sphere x r = closedBall x r := by
      ext y
      simp only [mem_union,mem_ball,mem_sphere,mem_closedBall,le_iff_lt_or_eq]
    rw [capAt,rimAt,← image_union,h]
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed) ?_
    rintro _ ⟨z,k,rfl⟩
    rw [← closure_ball x i.ne'] at k
    exact mem_closure_image OnePoint.continuous_coe.continuousAt k
  rintro _ ⟨z,_,rfl⟩
  apply LocalSide.image (f := OnePoint.some) _ OnePoint.isOpenEmbedding_coe
  intro W k
  obtain ⟨δ,t,w⟩ := Metric.mem_nhds_iff.mp k
  exact ⟨_,inter_subset_inter_left _ w,((convex_ball z δ).inter (convex_ball x r)).isPreconnected,
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z t)) self_mem_nhdsWithin⟩

theorem compact_ball (x : E) {r : ℝ} (i : 0 < r) :
    closure (capAt x r) = OnePoint.some '' closedBall x r := by
  rw [(bank_ball x i).edge,capAt,rimAt,← image_union]
  congr 1
  exact Metric.ball_union_sphere

variable [FiniteDimensional ℝ E]

omit [ProperSpace E] in
theorem inversion_fixes (x : E) : EqOn (involution x) id (rimAt x 1) := by
  rintro _ ⟨z,h,rfl⟩
  rw [mem_sphere] at h
  have n : z ≠ x := dist_pos.mp (by rw [h]; exact one_pos)
  change swap x z = ↑z
  rw [swap_of_ne n,invAt,h,inv_one,one_pow,one_smul,sub_add_cancel]

omit [ProperSpace E] in
theorem inversion_swaps (x : E) : involution x '' capAt x 1 = farAt x 1 := by
  ext z
  rw [show involution x '' capAt x 1 = (involution x).symm ⁻¹' capAt x 1 from congrFun (involution x).symm.image_symm _]
  change swap x z ∈ capAt x 1 ↔ z ∈ farAt x 1
  induction z using OnePoint.rec with
  | infty =>
    change (↑x : OnePoint E) ∈ capAt x 1 ↔ _
    simp [capAt,farAt]
  | coe z =>
    rcases eq_or_ne z x with rfl|n
    · simp [capAt,farAt,swap_self]
    rw [swap_of_ne n,capAt,OnePoint.coe_injective.mem_set_image,mem_ball,dist_invAt,
      inv_lt_one₀ (dist_pos.mpr n),farAt,mem_compl_iff,OnePoint.coe_injective.mem_set_image,
      mem_closedBall,not_le]

theorem model (x : E) : Split (rimAt x 1) (capAt x 1) (farAt x 1) := by
  have g := bank_ball x zero_lt_one
  have h := g.image (involution x)
  rw [(inversion_fixes x).image_eq,image_id,inversion_swaps] at h
  refine ⟨g,h,disjoint_left.mpr fun _ m q => q (image_mono ball_subset_closedBall m),?_⟩
  ext z
  induction z using OnePoint.rec with
  | infty => simp [rimAt,capAt,farAt]
  | coe z =>
    simp only [mem_compl_iff,mem_union,rimAt,capAt,farAt,OnePoint.coe_injective.mem_set_image,
      mem_sphere,mem_ball,mem_closedBall,not_le,ne_iff_lt_or_gt]

end
end
end Tame.Banks

end
