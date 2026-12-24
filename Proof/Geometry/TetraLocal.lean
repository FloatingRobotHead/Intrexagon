module
public import VertexInj
public import InteriorLines
public import BoundaryCofaces
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial unitInterval
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)
  {x : H.B.X} {i j : D.V}

theorem extra_near (hi : i ∈ D.extra x) {W : Set H.B.X} (near : W ∈ 𝓝 x) :
    (W ∩ D.star i).Nonempty := by
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,zero_lt_one⟩
  have hx : x ∈ D.closedStar i := hi.2
  have hit : ∀ᶠ t in 𝓝[<] (1 : I), D.starRay i x hx t ∈ W :=
    (D.starRay_continuous i x hx).continuousWithinAt
    (x := 1) (s := Iio 1) (show W ∈ 𝓝 (D.starRay i x hx 1) by rwa [D.starRay_one])
  obtain ⟨t,h,ht⟩ := (hit.and self_mem_nhdsWithin).exists
  refine ⟨_,h,?_⟩
  exact (D.starRay_in_star i ⟨x,hx,hi.1⟩ t).mpr ht

theorem extra_inside (charts : HasBoundaryCharts H.interiorSetᶜ)
    (card : {i | x ∈ D.star i}.ncard = 3)
    {y : H.B.X} (sub : ∀ j, x ∈ D.star j → y ∈ D.star j)
    (miss : x ∉ D.star i) (yi : y ∈ D.star i) : y ∈ H.interiorSet := by
  by_contra h
  have lt : {k | x ∈ D.star k} ⊂ {k | y ∈ D.star k} :=
    ⟨fun ⦃k⦄ => sub k,fun back => miss (back yi)⟩
  exact (ncard_lt_ncard lt).not_ge ((D.boundary_size charts h).trans_eq card.symm)

theorem single_extra (card : {i | x ∈ D.star i}.ncard = 3)
    {G : Set H.B.X} (conn : IsPreconnected G)
    (base : ∀ y ∈ G, ∀ k, x ∈ D.star k → y ∈ D.star k)
    (more : ∀ y ∈ G, ∃ k, x ∉ D.star k ∧ y ∈ D.star k)
    (hi : x ∉ D.star i) (hj : x ∉ D.star j)
    (a : (G ∩ D.star i).Nonempty) (b : (G ∩ D.star j).Nonempty) : i = j := by
  let _ := isPreconnected_iff_preconnectedSpace.mp conn
  choose g hg using fun y : G => more y y.property
  have uniq (y : G) (k) (miss : x ∉ D.star k) (hit : y.val ∈ D.star k) : k = g y := by
    have h : k ∈ {j | y.val ∈ D.star j} := hit
    rw [D.fourth card (base _ y.property) (hg y).1 (hg y).2] at h
    exact h.resolve_right miss
  have lc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [(continuous_subtype_val.tendsto y).eventually
      ((D.K.star_open D.e (g y)).mem_nhds (hg y).2)] with z hz
    exact (uniq z _ (hg y).1 hz).symm
  obtain ⟨y,yG,yi⟩ := a
  obtain ⟨z,zG,zj⟩ := b
  exact (uniq ⟨y,yG⟩ i hi yi).trans ((lc.apply_eq_of_preconnectedSpace _ _).trans
    (uniq ⟨z,zG⟩ j hj zj).symm)

theorem boundary_unique (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (card : {i | x ∈ D.star i}.ncard = 3) (hx : x ∉ H.interiorSet)
    (hi : i ∈ D.extra x) (hj : j ∈ D.extra x) : i = j := by
  obtain ⟨U,near,conn⟩ := H.interior_slice cf charts (D.stars_near x)
  have hit (k) (hk : k ∈ D.extra x) :
      ((U ∩ ({y | ∀ j, x ∈ D.star j → y ∈ D.star j} ∩ H.interiorSet)) ∩ D.star k).Nonempty := by
    obtain ⟨y,⟨wy,sub⟩,yk⟩ := D.extra_near hk (inter_mem near (D.stars_near x))
    exact ⟨y,⟨wy,sub,D.extra_inside charts card sub hk.1 yk⟩,yk⟩
  exact D.single_extra card conn (fun _ h => h.2.1) (fun _ h => D.grows hx h.2.2)
    hi.1 hj.1 (hit i hi) (hit j hj)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
