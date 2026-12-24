module
public import TetraLocal

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial
open scoped Classical
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)
    {x : H.B.X} {L : R3 →ₗ[ℝ] ℝ} {i j : D.V} {a b : ℝ}

theorem positive_unique (cf : Continuous F)
    (card : {i | x ∈ D.star i}.ncard = 3) (hx : x ∈ H.interiorSet)
    {v : D.V → R3} (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    {c : ℝ} (flat : ∀ i, x ∈ D.star i → L (v i) = c)
    (hi : i ∈ D.extra x) (hj : j ∈ D.extra x)
    (si : c < L (v i)) (sj : c < L (v j)) : i = j := by
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx
  let A := {y | ∀ k, x ∈ D.star k → y ∈ D.star k}
  let G := {y | c < L (P.e (H.r.q y))}
  have reg : ∀ᶠ y in 𝓝 x, y ∈ A ∩ G ↔ e y ∈ {z | c < L z} := by
    filter_upwards [D.stars_near x] with y hy
    have E : P.e (H.r.q y) = e y := congrFun eq y
    exact (and_iff_right (show y ∈ A from hy)).trans
      (show c < L (P.e (H.r.q y)) ↔ c < L (e y) by rw [E])
  obtain ⟨U,near,conn⟩ := vertex_slice e src _ reg fun r _ =>
    ((convex_ball _ r).inter (convex_halfSpace_gt L.isLinear c)).isPreconnected
  have hit (k) (hk : k ∈ D.extra x) (sg : c < L (v k)) :
      ((U ∩ (A ∩ G)) ∩ D.star k).Nonempty := by
    obtain ⟨y,⟨wy,sub⟩,yk⟩ := D.extra_near hk (inter_mem near (D.stars_near x))
    refine ⟨y,⟨wy,sub,sub_pos.mp ?_⟩,yk⟩
    rw [D.projected_height aff L c y,Fintype.sum_eq_single k]
    · exact mul_pos (show 0 < (D.e.symm y).val k from yk) (sub_pos.mpr sg)
    intro t ne
    by_cases h : y ∈ D.star t
    · have ht : t ∈ {i | y ∈ D.star i} := h
      rw [D.fourth card sub hk.1 yk] at ht
      rw [flat t (ht.resolve_left ne),sub_self,mul_zero]
    rw [not_ne_iff.mp (mt (D.in_star_iff y t).mpr h),zero_mul]
  refine D.single_extra card conn (fun _ h => h.2.1) ?_ hi.1 hj.1 (hit i hi si) (hit j hj sj)
  intro y hy
  by_contra! small
  exact (show c < L (P.e (H.r.q y)) from hy.2.2).ne'
    (D.triangle_height aff fun t ht => flat t (by_contra fun h => small t h ht))

theorem triangle_sides (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (x : H.B.X)
    (card : {i | x ∈ D.star i}.ncard = 3) :
    (D.extra x).ncard = if x ∈ H.interiorSetᶜ then 1 else 2 := by
  split
  · next hx =>
      obtain ⟨y,keep,hy⟩ := H.interior_near charts (D.stars_near x)
      obtain ⟨i,miss,hit⟩ := D.grows hx hy
      have hi : i ∈ D.extra x := ⟨miss,y,hit,keep⟩
      exact ncard_eq_one.mpr ⟨i,Subset.antisymm
        (fun _ hj => D.boundary_unique cf charts card hx hj hi) (singleton_subset_iff.mpr hi)⟩
  rename_i hx
  have inside : x ∈ H.interiorSet := not_not.mp hx
  obtain ⟨v,aff⟩ := D.project_cells
  obtain ⟨L,c,nz,flat⟩ := triangle_normal v _ card
  have minus (t) (ht : x ∈ D.star t) : (-L) (v t) = -c := congrArg Neg.neg (flat t ht)
  obtain ⟨i,hi,pi⟩ := D.extra_direction cf inside aff nz flat
  obtain ⟨j,hj,nj⟩ := D.extra_direction cf inside aff (neg_ne_zero.mpr nz) minus
  have nj' : L (v j) < c := neg_lt_neg_iff.mp nj
  have ne : i ≠ j := fun eq => nj'.not_gt (eq ▸ pi)
  refine ncard_eq_two.mpr ⟨i,j,ne,Subset.antisymm ?_ (insert_subset_iff.mpr
    ⟨hi,singleton_subset_iff.mpr hj⟩)⟩
  intro k hk
  rcases lt_trichotomy c (L (v k)) with pos | eq | neg
  · exact Or.inl (D.positive_unique cf card inside aff flat hk hi pos pi)
  · exfalso
    obtain ⟨miss,y,yi,sub⟩ := hk
    have at_y : ∀ j, y ∈ D.star j → L (v j) = c := by
      intro t ht
      have h : t ∈ {k | y ∈ D.star k} := ht
      rw [D.fourth card sub miss yi] at h
      rcases h with rfl|h
      · exact eq.symm
      exact flat t h
    obtain ⟨t,⟨ny,z,zt,s'⟩,_⟩ := D.extra_direction cf (D.extra_inside charts card sub miss yi)
      aff nz at_y
    have mem : t ∈ {k | z ∈ D.star k} := zt
    rw [D.fourth card (fun k h => s' k (sub k h)) miss (s' _ yi),← D.fourth card sub miss yi] at mem
    exact ny mem
  exact Or.inr (D.positive_unique cf card inside aff minus hk hj (neg_lt_neg neg) nj)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
