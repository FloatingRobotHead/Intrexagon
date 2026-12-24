module
public import FaceControl
public import DiskIncidence

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter Tower.Complex.DiskEdge
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V}

abbrev Coords (V : Type) := (V → ℝ) × (V → ℝ)
def stations (K : Tower.Complex V) (x : Coords V) : Set (Finset V × Finset V) :=
  facetsAt K x.1 ×ˢ facetsAt K x.2

theorem facets_single {x : V → ℝ} {S : Finset V} (s : S ∈ facetsAt K x)
    (card : (coeffs x).card = 3) : (facetsAt K x).ncard = 1 := by
  apply Set.ncard_eq_one.mpr
  have same (L) (h : L ∈ facetsAt K x) : coeffs x = L :=
    Finset.eq_of_subset_of_card_le h.2.1 (h.1.trans card.symm).le
  refine ⟨S,Set.ext fun L => ?_⟩
  exact ⟨fun h => (same L h).symm.trans (same S s),fun e => (mem_singleton_iff.mp e).symm ▸ s⟩

structure CollisionData (K : Tower.Complex V) (v : V → R3) (W : Set V)
    (B : Set (Coords V)) : Prop where
  generic : Generic W v
  near : ∀ x ∈ B, (stations K x).Nonempty
  valid : ∀ x ∈ B, ∀ P ∈ stations K x, admissible K W P.1 P.2 ∧
    x ∈ facePair K v P.1 P.2 ∧ facePair K v P.1 P.2 ⊆ B
  count : ∀ x ∈ B, ((coeffs x.1).card = 2 ∧ (coeffs x.2).card = 3 ∨
    (coeffs x.1).card = 3 ∧ (coeffs x.2).card = 2) → (stations K x).ncard = 2
  swap : ∀ x ∈ B, x.swap ∈ B

variable [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U} {M : Mesh q D}

omit [T2Space X] in

private theorem Mesh.coface (M : Mesh q D) (z : StandardDisk) (hz : ‖z.val‖ < M.b)
    (pair : ∀ u, ‖u.val‖ < M.b → (coeffs (M.coord u).val).card = 2 →
      (facetsAt M.K (M.coord u).val).ncard = 2) :
    (facetsAt M.K (M.coord z).val).Nonempty := by
  let x := M.coord z
  let s := {y : ↥M.K.points | ‖(M.coord.symm y).val‖ < M.b ∧ coeffs x.val ⊆ coeffs y.val}
  have hx : ‖(M.coord.symm x).val‖ < M.b := by simpa [x]
  have nh : s ∈ 𝓝 x := by
    have inside : ∀ᶠ y in 𝓝 x, ‖(M.coord.symm y).val‖ < M.b :=
      M.coord.symm.continuous.subtype_val.norm.continuousAt (gt_mem_nhds hx)
    refine inside.and ?_
    change ∀ᶠ y in 𝓝 x, ∀ ⦃i⦄, i ∈ coeffs x.val → i ∈ coeffs y.val
    simp only [coeffs_mem]
    apply eventually_all.mpr
    exact fun i => eventually_all.mpr fun hi => coord_nhds x i hi
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((M.K.total _ x.property).trans_ne one_ne_zero)
  by_contra no
  have off (y) (hy : y ∈ s) (j) (ji : j ≠ i) : y.val j = 0 := by
    by_contra hj
    have low : 1 < (coeffs y.val).card :=
      Finset.one_lt_card.mpr ⟨j,coeffs_mem.mpr hj,i,hy.2 (coeffs_mem.mpr hi),ji⟩
    have high : (coeffs y.val).card ≤ 3 := by
      rw [← Set.ncard_coe_finset,show (↑(coeffs y.val) : Set M.V) = {k | y.val k ≠ 0}
        from Set.ext fun _ => coeffs_mem]
      exact M.dim _ y.property
    by_cases three : (coeffs y.val).card = 3
    · exact no ⟨_,three,hy.2,_,y.property,fun _ h => coeffs_mem.mp h⟩
    have n := pair _ hy.1
    rw [M.coord.apply_symm_apply] at n
    obtain ⟨S,hS⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (facetsAt M.K y.val).ncard by
      rw [n (le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne high three)) low)]; decide)
    exact no ⟨S,hS.1,hy.2.trans hS.2.1,hS.2.2⟩
  apply no_half M.coord (hx.trans (M.lt.trans M.small)) nh
    (f := fun _ => (0,0)) continuous_const _ rfl (fun _ _ => le_rfl)
  exact fun y hy u hu _ => Tower.Complex.from_all_but_one y u i fun j ji => (off y hy j ji).trans (off u hu j ji).symm

theorem Mesh.collision_data {u : Orientation M.V} (coh : u.Coherent M.K) (protect : M.Protected E) (loc : IsLocallyInjective q)
    {v : M.V → R3} (gen : Generic M.W v)
    (linear : ∀ z, q (E.shadow z) = affine v (M.coord z)) :
    CollisionData M.K v M.W (doubleCoords M.coord E.shadow) := by
  have small {z w} (ne : z ≠ w) (eq : E.shadow z = E.shadow w) :
      ‖z.val‖ < M.b := lt_of_not_ge (fun h => ne (protect z w h eq))
  have card (z) (hz : ‖z.val‖ < M.b) (n : (coeffs (M.coord z).val).card = 2) :
      (facetsAt M.K (M.coord z).val).ncard = 2 :=
    M.K.disk_pair M.coord coh z (hz.trans (M.lt.trans M.small)) _ (fun _ => coeffs_mem) n
  have coface := fun z h => M.coface z h card
  constructor
  · exact gen
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩
    exact (coface z (small ne eq)).prod (coface w (small ne.symm eq.symm))
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩ ⟨S,T⟩ ⟨hs,ht⟩
    have sz : (M.coord z).val ∈ M.K.core S :=
      core_of_coeffs (M.coord z).property hs.2.1
    have tw : (M.coord w).val ∈ M.K.core T :=
      core_of_coeffs (M.coord w).property ht.2.1
    have hit : pairCoords M.coord (z,w) ∈ facePair M.K v S T :=
      ⟨sz,tw,(linear z).symm.trans ((congrArg q eq).trans (linear w))⟩
    obtain ⟨dis,whole⟩ := whole_pair M.coord v E.continuous E.locally loc linear hs.2.2 ht.2.2 ne eq hit
    exact ⟨⟨hs.2.2,ht.2.2,M.movable z (small ne eq) hs,
        M.movable w (small ne.symm eq.symm) ht,dis⟩,hit,whole⟩
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩ h
    have sz := small ne eq
    have tw := small ne.symm eq.symm
    change ((facetsAt M.K (M.coord z).val) ×ˢ (facetsAt M.K (M.coord w).val)).ncard = 2
    rw [Set.ncard_prod]
    rcases h with ⟨hz,hw⟩|⟨hz,hw⟩
    · rw [card z sz hz,facets_single (coface w tw).choose_spec hw,mul_one]
    · rw [card w tw hw,facets_single (coface z sz).choose_spec hz,one_mul]
  · rintro _ ⟨⟨z,w⟩,⟨ne,eq⟩,rfl⟩
    exact ⟨(w,z),⟨ne.symm,eq.symm⟩,rfl⟩

end
end WeakSakuma.Position
end
