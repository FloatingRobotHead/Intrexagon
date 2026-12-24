module

public import Intrexagon.RealComponents
public import Intrexagon.SignedSweep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

variable {X : Type} [MetricSpace X] {S I : Set ℝ} {U V F : Set X} {k : ℝ → X}

theorem embedded_on (comp : IsCompact I) (c : ContinuousOn k I) (inj : InjOn k I)
    (sub : S ⊆ I) : IsEmbedding (S.domRestrict k) := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp comp
  have e := (continuousOn_iff_continuous_domRestrict.mp c).isClosedEmbedding
    (fun i j h => Subtype.ext (inj i.property j.property h))
  exact e.isEmbedding.comp (.inclusion sub)

theorem on_components (e : IsEmbedding (S.domRestrict k))
    (u : IsOpen U) (v : IsOpen V)
    (ok : ∀ x ∈ S, MapsTo k (connectedComponentIn S x) U ∨ MapsTo k (connectedComponentIn S x) V) :
    ∃ W : Set S, IsClopen W ∧ W ⊆ S.domRestrict k ⁻¹' U ∧ Wᶜ ⊆ S.domRestrict k ⁻¹' V := by
  obtain ⟨A,a,f⟩ := isOpen_induced_iff.mp (u.preimage e.continuous)
  obtain ⟨B,b,g⟩ := isOpen_induced_iff.mp (v.preimage e.continuous)
  rw [← f,← g]
  apply two_groups a b
  intro x m
  rcases ok x m with yes|no
  · left
    intro y n
    have t : (⟨y,connectedComponentIn_subset _ _ n⟩ : S) ∈ S.domRestrict k ⁻¹' U := yes n
    rwa [← f] at t
  right
  intro y n
  have t : (⟨y,connectedComponentIn_subset _ _ n⟩ : S) ∈ S.domRestrict k ⁻¹' V := no n
  rwa [← g] at t

theorem two_stops (e : IsEmbedding (S.domRestrict k)) (cf : IsClosed F)
    (away : ∀ i ∈ S, k i ∉ F) (u : IsOpen U) (v : IsOpen V)
    (ok : ∀ x ∈ S, MapsTo k (connectedComponentIn S x) U ∨ MapsTo k (connectedComponentIn S x) V) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ F ⊆ A ∩ B ∧
      ∀ i ∈ S, (k i ∈ U ∧ k i ∉ A ∧ k i ∈ B) ∨ (k i ∈ V ∧ k i ∈ A ∧ k i ∉ B) := by
  obtain ⟨W,w,l,r⟩ := on_components e u v ok
  let H (Z : Set S) := F ∪ closure (S.domRestrict k '' Z)
  have a (Z : Set S) (h : IsClosed Z) (i : S) : k i ∈ H Z ↔ i ∈ Z := by
    change k i ∈ F ∪ closure (S.domRestrict k '' Z) ↔ i ∈ Z
    rw [mem_union,or_iff_right (away _ i.property)]
    change i ∈ S.domRestrict k ⁻¹' closure (S.domRestrict k '' Z) ↔ i ∈ Z
    rw [← e.closure_eq_preimage_closure_image,h.closure_eq]
  refine ⟨H Wᶜ,H W,cf.union isClosed_closure,cf.union isClosed_closure,
    subset_inter subset_union_left subset_union_left,?_⟩
  intro i m
  have h := a W w.isClosed ⟨i,m⟩
  have n := a Wᶜ w.compl.isClosed ⟨i,m⟩
  by_cases b : (⟨i,m⟩ : S) ∈ W
  · exact Or.inl ⟨l b,fun g => n.mp g b,h.mpr b⟩
  exact Or.inr ⟨r b,n.mpr b,fun z => b (h.mp z)⟩

end
end Tame.Flow

end
