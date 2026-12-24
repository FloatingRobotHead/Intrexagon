module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

@[expose] public section
namespace Tame
open Set Function Topology
noncomputable section
local notation "P" => (ℝ × ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem regular_value_open (a : P →ᵃ[ℝ] E) :
    ∃ U : Set E, IsOpen U ∧ Dense U ∧ ∀ p ∈ U, ∀ x, a x = p → Surjective a.linear := by
  by_cases h : Surjective a.linear
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ _ _ => h⟩
  have small : Dense (a.linear.range : Set E)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl,← not_nonempty_iff_eq_empty]
    exact fun n => h (LinearMap.range_eq_top.mp (a.linear.range.eq_top_of_nonempty_interior' n))
  let T := Homeomorph.subRight (a 0)
  refine ⟨T ⁻¹' (a.linear.range : Set E)ᶜ,
    a.linear.range.isClosed_of_finiteDimensional.isOpen_compl.preimage T.continuous,
    small.preimage T.isOpenMap,?_⟩
  rintro _ m x rfl
  exact False.elim (m ⟨_,a.linear_apply_vsub x 0⟩)

theorem plane_perturb (dim : 2 ≤ Module.finrank ℝ E) (F : P → E)
    (pl : ∃ S : Set (P →ᵃ[ℝ] E), S.Finite ∧ ∀ x, ∃ a ∈ S, F x = a x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : E, ‖p‖ < ε ∧ {x | F x = p}.Finite ∧ (∀ x, F x = p → Module.finrank ℝ E = 2) := by
  obtain ⟨S,hS,pick⟩ := pl
  have : Countable S := hS.countable.to_subtype
  choose U op den good using fun a : P →ᵃ[ℝ] E => regular_value_open a
  have dense : Dense (⋂ i : S, U i.val) :=
    dense_iInter_of_isOpen (fun i => op i.val) (fun i => den i.val)
  obtain ⟨p,reg,small⟩ := dense.exists_dist_lt 0 he
  have sur (a) (ha : a ∈ S) := good a p (mem_iInter.mp reg ⟨a,ha⟩)
  have two : Module.finrank ℝ P = 2 := by simp [Module.finrank_prod]
  have rank (a) (ha : a ∈ S) (x) (eq : a x = p) : Module.finrank ℝ E = 2 :=
    le_antisymm ((LinearMap.finrank_le_finrank_of_surjective (sur a ha x eq)).trans_eq two) dim
  have each : ∀ a ∈ S, {x | a x = p}.Finite := by
    intro a ha
    apply Set.Subsingleton.finite
    intro x hx y hy
    have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (two.trans (rank a ha x hx).symm)).mpr (sur a ha x hx)
    exact (a.linear_injective_iff.mp inj) (Eq.trans hx (Eq.symm hy))
  refine ⟨p,by simpa [dist_comm] using small,(hS.biUnion each).subset ?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,e⟩ := pick x
    exact mem_biUnion ha (e.symm.trans hx)
  intro x hx
  obtain ⟨a,ha,e⟩ := pick x
  exact rank a ha x (e.symm.trans hx)

end
end Tame
