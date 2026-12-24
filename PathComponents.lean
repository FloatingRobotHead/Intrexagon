module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Topology

theorem quotient_locallyConnected {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyConnectedSpace A] {f : A → B} (hf : IsQuotientMap f) :
    LocallyConnectedSpace B := by
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U ho x _
  apply hf.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  change f y ∈ connectedComponentIn U x at hy
  have mem : y ∈ f ⁻¹' U := connectedComponentIn_subset U x hy
  have hn := connectedComponentIn_mem_nhds ((ho.preimage hf.continuous).mem_nhds mem)
  apply Filter.mem_of_superset hn
  intro z hz
  change f z ∈ connectedComponentIn U x
  rw [connectedComponentIn_eq hy]
  exact connectedComponentIn_mono (f y) (image_preimage_subset f U)
    (hf.continuous.mapsTo_connectedComponentIn mem hz)

theorem path_locallyConnected {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : ℝ} {f : Icc a b → X} (hf : Continuous f) :
    LocallyConnectedSpace (range f) := by
  letI := (show Convex ℝ (Icc a b) from convex_Icc _ _).locPathConnectedSpace
  exact quotient_locallyConnected
    (IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hf.rangeFactorization)

variable {X : Type*} [TopologicalSpace X] [T1Space X]

variable [LocallyConnectedSpace X] [PreconnectedSpace X]

theorem puncture_closure {x y : X} (h : y ≠ x) :
    x ∈ closure (connectedComponentIn {x}ᶜ y) := by
  have hy : y ∈ ({x}ᶜ : Set X) := h
  have mem := mem_connectedComponentIn hy
  by_contra miss
  have sub : closure (connectedComponentIn {x}ᶜ y) ⊆ {x}ᶜ := by
    rintro z hz rfl
    exact miss hz
  have cl : IsClosed (connectedComponentIn {x}ᶜ y) :=
    isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure mem) sub)
  have both : IsClopen (connectedComponentIn {x}ᶜ y) :=
    ⟨cl, isClosed_singleton.isOpen_compl.connectedComponentIn⟩
  apply miss
  apply subset_closure
  rw [both.eq_univ ⟨y, mem⟩]
  exact mem_univ _

theorem puncture_dense_pair {D : Set X} (hD : Dense D) {x y : X} (h : y ≠ x) :
    ∃ p ∈ connectedComponentIn {x}ᶜ y, ∃ q ∈ connectedComponentIn {x}ᶜ y,
      p ∈ D ∧ q ∈ D ∧ p ≠ q := by
  have ho : IsOpen (connectedComponentIn {x}ᶜ y) :=
    isClosed_singleton.isOpen_compl.connectedComponentIn
  obtain ⟨p, hpD, hp⟩ := hD.exists_mem_open ho ⟨y, mem_connectedComponentIn h⟩
  have nonempty : (connectedComponentIn {x}ᶜ y \ {p}).Nonempty := by
    by_contra hn
    have sub : connectedComponentIn {x}ᶜ y ⊆ {p} := by
      intro q hq
      by_contra hqp
      exact hn ⟨q, hq, hqp⟩
    have eq : x = p := closure_minimal sub isClosed_singleton (puncture_closure h)
    exact (connectedComponentIn_subset _ _ hp) eq.symm
  obtain ⟨q, hqD, hq, ne⟩ := hD.exists_mem_open (ho.sdiff isClosed_singleton) nonempty
  exact ⟨p, hp, q, hq, hpD, hqD, Ne.symm ne⟩

theorem puncture_component_dense_pair {D : Set X} (hD : Dense D) {x : X}
    (e : ↥({x}ᶜ : Set X)) :
    ∃ p ∈ connectedComponent e, ∃ q ∈ connectedComponent e,
      p.val ∈ D ∧ q.val ∈ D ∧ p.val ≠ q.val := by
  have pair := puncture_dense_pair hD (show e.val ≠ x from e.property)
  rw [connectedComponentIn_eq_image e.property] at pair
  obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rest⟩ := pair
  exact ⟨p, hp, q, hq, rest⟩

end Tame

end
