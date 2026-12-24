module
public import TetraSides
public import PureTop
public import InteriorLines
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Tower Radial Terminal
open scoped Classical
noncomputable section

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
    {H : P.Rise f} (D : H.Triangulation)

theorem coface_pair (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (t : Overlap D.star 3) :
    {s : Overlap D.star 4 | t.val ⊆ s.val}.ncard =
      if (↑t.val : Set D.V) ⊆ W then 1 else 2 := by
  obtain ⟨x,eq⟩ := D.overlap_point t (by decide)
  have card : {i | x ∈ D.star i}.ncard = 3 := by
    rw [eq, Set.ncard_coe_finset,t.property.1]
  rw [← D.extra_count eq,D.triangle_sides cf charts x card]
  simp only [D.mark_bd bd x,eq]

theorem point_coface (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (x : H.B.X) : ∃ s : Overlap D.star 4, ∀ i, x ∈ D.star i → i ∈ s.val := by
  obtain ⟨v,aff⟩ := D.project_cells
  obtain ⟨y,⟨_,off⟩,keep⟩ := (H.interior_lines_dense cf charts
    (fun p : D.V × D.V => v p.1) (fun p => v p.2 - v p.1)).inter_nhds_nonempty (D.stars_near x)
  suffices ∃ s : Overlap D.star 4, {i | y ∈ D.star i} ⊆ (↑s.val : Set D.V) by
    obtain ⟨s,hs⟩ := this
    exact ⟨s,fun i hi => hs (keep i hi)⟩
  rcases (D.off_edges aff off).eq_or_lt with card|lt
  · obtain ⟨t,ht⟩ := D.simplex y Subset.rfl card.symm
    obtain ⟨W,bd⟩ := D.boundary
    have pos : 0 < {s : Overlap D.star 4 | t.val ⊆ s.val}.ncard := by
      rw [D.coface_pair cf charts bd]
      split <;> decide
    obtain ⟨s,hs⟩ := (Set.ncard_pos (toFinite _)).mp pos
    exact ⟨s,ht.symm.subset.trans (Finset.coe_subset.mpr hs)⟩
  have le := D.dim (D.e.symm y)
  rw [← D.support_eq y] at le
  obtain ⟨s,eq⟩ := D.simplex y Subset.rfl (le.antisymm lt)
  exact ⟨s,eq.symm.subset⟩

theorem vertex_cofaces (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (v : D.V) : ∃ t : Overlap D.star 4, v ∈ t.val := by
  obtain ⟨x,hx⟩ := D.asLoop.star_nonempty v
  obtain ⟨s,h⟩ := D.point_coface cf charts x
  exact ⟨s,h v hx⟩

theorem constant_on_stars {Y : Type*} (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (M : Set D.V) (small : M.ncard ≤ 3)
    (op : IsOpen {x | M ⊆ {k | x ∈ D.star k}})
    (conn : IsPreconnected {x | M ⊆ {k | x ∈ D.star k}})
    (w : ∀ s : Overlap D.star 4, M ⊆ (↑s.val : Set D.V) → Y)
    (same : ∀ i hi j hj, ∀ t : Overlap D.star 3, M ⊆ (↑t.val : Set D.V) →
      t.val ⊆ i.val → t.val ⊆ j.val → w i hi = w j hj) :
    ∀ i hi j hj, w i hi = w j hj := by
  classical
  obtain ⟨v,aff⟩ := D.project_cells
  let a := fun p : D.V × D.V => v p.1
  let b := fun p : D.V × D.V => v p.2 - v p.1
  let G := {x : H.B.X | x ∈ H.interiorSet ∧
    ¬ ∃ p : D.V × D.V, ∃ t : ℝ, P.e (H.r.q x) = a p + t • b p}
  let A := {x | M ⊆ {k | x ∈ D.star k}} ∩ G
  letI : PreconnectedSpace ↥A := isPreconnected_iff_preconnectedSpace.mp
    (H.patch_lines cf charts op conn a b)
  choose p hp using D.point_coface cf charts
  let W (x : A) := w (p x) (fun _ hk => hp x _ (x.property.1 hk))
  have lc : IsLocallyConstant W := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨T,inc,sub,card⟩ :=
      Set.exists_subsuperset_card_eq x.property.1 small (D.off_edges aff x.property.2.2)
    obtain ⟨t,eq⟩ := D.simplex x.val sub card
    subst T
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (D.stars_near x.val)] with y hy
    have ht (k) (hk : k ∈ t.val) : x.val ∈ D.star k := sub hk
    exact same _ _ _ _ t inc (fun k hk => hp y _ (hy _ (ht k hk)))
      (fun k hk => hp x _ (ht k hk))
  have hit (s hs) : w s hs ∈ range W := by
    obtain ⟨x,hx⟩ := s.property.2
    have dense : Dense G := H.interior_lines_dense cf charts a b
    obtain ⟨y,hg,hy⟩ := dense.inter_nhds_nonempty (D.stars_near x)
    have sub : s.val ⊆ (p y).val := fun k hk => hp y k (hy k (hx k hk))
    have eq : s = p y := Subtype.ext (Finset.eq_of_subset_of_card_le sub
      (by rw [s.property.1,(p y).property.1]))
    subst s
    exact ⟨⟨y,fun k hk => hy k (hx k (hs hk)),hg⟩,rfl⟩
  intro i hi j hj
  obtain ⟨x,hx⟩ := hit i hi
  obtain ⟨y,hy⟩ := hit j hj
  exact hx.symm.trans ((lc.apply_eq_of_preconnectedSpace x y).trans hy)

theorem tetra_connected (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∀ w : Overlap D.star 4 → Bit,
      (∀ i j, (∃ t : Overlap D.star 3, t.val ⊆ i.val ∧ t.val ⊆ j.val) → w i = w j) →
      ∀ i j, w i = w j := by
  classical
  intro w same i j
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  have : ConnectedSpace H.B.X := H.last.connected H.cg
  apply D.constant_on_stars cf charts ∅ (by simp) (by simp) (by simp [isPreconnected_univ])
    (fun s _ => w s) (fun i _ j _ t _ a b => same i j ⟨t,a,b⟩)
    i (empty_subset _) j (empty_subset _)

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
