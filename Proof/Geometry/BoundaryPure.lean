module
public import PureTop
public import PlanarOpen

@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Metric Filter
noncomputable section

theorem no_plane_line {p : Plane} {U : Set Plane} (hu : U ∈ 𝓝 p)
    (f : Plane → ℝ) (c : ContinuousOn f U) (inj : InjOn f U) : False := by
  have a := plane_interior (f := fun x => (f x,(0 : ℝ))) hu (c.prodMk continuousOn_const)
    (fun _ hx _ hy e => inj hx hy (congrArg Prod.fst e))
  have b := isOpenMap_snd.image_mem_nhds a
  obtain ⟨t,ht,y,⟨z,_,rfl⟩,rfl⟩ := (dense_compl_singleton (0 : ℝ)).inter_nhds_nonempty b
  exact ht rfl

private theorem boundary_no_line {X : Type} [TopologicalSpace X] {E : Set X} {y : X}
    (hy : y ∈ E) (chart : BoundaryChartAt E y) {U : Set X} (near : U ∈ 𝓝 y)
    (f : X → ℝ) (cf : Continuous f) (inj : InjOn f (E ∩ U)) : False := by
  obtain ⟨e,src,bd⟩ := chart
  have tgt := e.map_source src
  let j := fun p : Plane => (⟨(p,0),show (0:ℝ) ≤ 0 from le_rfl⟩ : HalfSpace3)
  have cj : Continuous j := (continuous_id.prodMk continuous_const).subtype_mk _
  have eq : j (e y).val.1 = e y := Subtype.ext (Prod.ext rfl ((bd y src).mp hy).symm)
  let A := j ⁻¹' (e.target ∩ e.symm ⁻¹' U)
  have a : A ∈ 𝓝 (e y).val.1 := by
    apply cj.continuousAt
    rw [eq]
    exact inter_mem (e.open_target.mem_nhds tgt)
      (e.continuousAt_symm tgt (by rwa [e.left_inv src]))
  have c : ContinuousOn (e.symm ∘ j) A :=
    e.continuousOn_symm.comp cj.continuousOn (fun _ h => h.1)
  have mem (p : Plane) (hp : p ∈ A) : e.symm (j p) ∈ E ∩ U := by
    refine ⟨(bd _ (e.map_target hp.1)).mpr ?_,hp.2⟩
    rw [e.right_inv hp.1]
  apply no_plane_line a (f ∘ e.symm ∘ j) (cf.comp_continuousOn c)
  intro p hp q hq h
  have k := inj (mem p hp) (mem q hq) h
  exact congrArg (fun z : HalfSpace3 => z.val.1) (e.symm.injOn hp.1 hq.1 k)

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation)

theorem boundary_pure (charts : HasBoundaryCharts H.interiorSetᶜ) (x : H.B.X)
    (hx : x ∈ H.interiorSetᶜ) :
    ∃ y ∈ H.interiorSetᶜ, (∀ i, x ∈ D.star i → y ∈ D.star i) ∧
      {i | y ∈ D.star i}.ncard = 3 := by
  classical
  let supp := fun y : H.B.X => {i | y ∈ D.star i}
  let S := {y ∈ H.interiorSetᶜ | supp x ⊆ supp y}
  obtain ⟨y,⟨hy,inc⟩,maximal⟩ := Set.Finite.exists_maximalFor' supp S (toFinite _)
    ⟨x,hx,Subset.rfl⟩
  refine ⟨y,hy,fun _ m => inc m,?_⟩
  have le : (supp y).ncard ≤ 3 := D.boundary_size charts hy
  change (supp y).ncard = 3
  by_contra ne
  have small : (supp y).ncard ≤ 2 := by omega
  obtain ⟨a,b,pair⟩ := D.edge_pair y small
  have off (z) (hz : z ∈ H.interiorSetᶜ ∩ {z | ∀ k, y ∈ D.star k → z ∈ D.star k})
      (k) (ka : k ≠ a) (kb : k ≠ b) : (D.e.symm z).val k = 0 := by
    have yz : supp y ⊆ supp z := fun k h => hz.2 k h
    have sub : supp z ⊆ ({a,b} : Set D.V) := (maximal ⟨hz.1,inc.trans yz⟩ yz).trans pair
    rw [show supp z = _ from D.support_eq z] at sub
    exact by_contra fun nz => (sub nz).elim ka kb
  apply boundary_no_line hy (charts _ hy) (D.stars_near y)
    (fun z => (D.e.symm z).val b) ((continuous_apply b).comp D.e.symm.continuous.subtype_val)
  intro z hz w hw e
  apply D.e.symm.injective
  apply Tower.Complex.from_all_but_one _ _ a
  intro k ka
  by_cases kb : k = b
  · subst k
    exact e
  rw [off z hz k ka kb,off w hw k ka kb]

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
