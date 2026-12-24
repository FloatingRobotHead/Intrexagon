module

public import Tame.SmallFibers
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology
noncomputable section

variable {E : Type*} [TopologicalSpace E] [T2Space E] [NormalSpace E] {X : Set E}

private theorem tag_cutoff (cx : IsCompact X) {ι : Type*}
    (tag : X → ι) (lc : IsLocallyConstant tag) (a : ι) :
    ∃ f : C(E, ℝ), (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x : X, tag x = a → ∀ᶠ y in 𝓝 x.val, f y = 1) ∧
      (∀ x : X, tag x ≠ a → ∀ᶠ y in 𝓝 x.val, f y = 0) := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp cx
  let A := {x : X | tag x = a}
  have c : IsClopen A := lc.isClopen_fiber a
  have ca := (c.isClosed.isCompact.image continuous_subtype_val).isClosed
  have cb := (c.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have disj : Disjoint (Subtype.val '' A) (Subtype.val '' Aᶜ) :=
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨U,⟨u,uc⟩,V,⟨v,vc⟩,uv⟩ := (disjoint_nhdsSet_nhdsSet ca cb disj).exists_mem_filter_basis
    (closed_nhdsSet_basis _ ca) (closed_nhdsSet_basis _ cb)
  obtain ⟨f, fv, fu, fr⟩ := exists_continuous_zero_one_of_isClosed vc uc uv.symm
  refine ⟨f,fr,fun x hx => ?_,fun x hx => ?_⟩
  · exact Filter.mem_of_superset
      (mem_nhdsSet_iff_forall.mp u _ (mem_image_of_mem _ (show x ∈ A from hx))) fu
  exact Filter.mem_of_superset
    (mem_nhdsSet_iff_forall.mp v _ (mem_image_of_mem _ (show x ∈ Aᶜ from hx))) fv

theorem tag_weights (cx : IsCompact X) {ι : Type*} [DecidableEq ι]
    (tag : X → ι) (lc : IsLocallyConstant tag) (a₀ : ι) :
    ∃ (s : Finset ι) (g : ι → E → ℝ), (∀ x, tag x ∈ s) ∧
      (∀ a, Continuous (g a)) ∧ (∀ y a, 0 ≤ g a y) ∧ (∀ y, ∑ a ∈ s, g a y = 1) ∧
      ∀ x : X, ∀ᶠ y in 𝓝 x.val, ∀ a, g a y = if a = tag x then 1 else 0 := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp cx
  let s := insert a₀ lc.range_finite.toFinset
  have mem (x) : tag x ∈ s := Finset.mem_insert_of_mem (by simp)
  have build (r : Finset ι) (sub : r ⊆ s) :
      ∃ g : ι → E → ℝ, (∀ a, Continuous (g a)) ∧ (∀ y a, 0 ≤ g a y) ∧
        (∀ y, ∑ a ∈ s, g a y = 1) ∧
        ∀ x : X, tag x ∈ r → ∀ᶠ y in 𝓝 x.val, ∀ a, g a y = if a = tag x then 1 else 0 := by
    induction r using Finset.induction_on with
    | empty =>
      exact ⟨fun a _ => if a = a₀ then 1 else 0, fun _ => continuous_const,
        fun _ a => by by_cases eq : a = a₀ <;> simp [eq],fun _ => by simp [s],by simp⟩
    | @insert b r hb ih =>
      obtain ⟨bs,rs⟩ := Finset.insert_subset_iff.mp sub
      obtain ⟨g,c,p,u,n⟩ := ih rs
      obtain ⟨f,h,h₁,h₀⟩ := tag_cutoff cx tag lc b
      refine ⟨fun a y => (if a = b then f y else 0) + (1 - f y) * g a y,?_,?_,?_,?_⟩
      · intro a
        by_cases eq : a = b <;> simp [eq] <;> fun_prop
      · intro y a
        exact add_nonneg (by split; exact (h y).1; exact le_rfl)
          (mul_nonneg (sub_nonneg.mpr (h y).2) (p y a))
      · intro y
        rw [Finset.sum_add_distrib,← Finset.mul_sum,u]
        simp [bs]
      intro x hx
      rcases Finset.mem_insert.mp hx with eq|hx
      · filter_upwards [h₁ x eq] with y hy a
        simp [hy,eq]
      filter_upwards [h₀ x (fun e => hb (e ▸ hx)),n x hx] with y hy z a
      simp [hy,z]
  obtain ⟨g,c,p,u,n⟩ := build s (Finset.Subset.refl _)
  exact ⟨s,g,mem,c,p,u,fun x => n x (mem x)⟩

end
end Tame.Ray.Box.ConeTest

end
