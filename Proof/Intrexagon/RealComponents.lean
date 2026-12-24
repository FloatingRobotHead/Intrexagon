module

public import Intrexagon.ComponentGroups
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Function
noncomputable section

private theorem left_of_open {α : Type} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {S U : Set α} (x : S)
    (o : IsOpen U) (safe : ∀ y, Icc y x.val ⊆ S → y ≤ x.val → y ∈ U) :
    ∃ V : Set S, IsClopen V ∧ x ∈ V ∧ ∀ y ∈ V, y.val ≤ x.val → y.val ∈ U := by
  let T := (S ∩ Iic x.val) \ U
  rcases T.eq_empty_or_nonempty with t|n
  · refine ⟨univ,isClopen_univ,mem_univ _,fun y _ l => by_contra fun m => ?_⟩
    exact notMem_empty y.val (t ▸ (show y.val ∈ T from ⟨⟨y.property,l⟩,m⟩))
  have b : BddAbove T := ⟨x.val,fun _ m => m.1.2⟩
  have e := csSup_le n (show ∀ y ∈ T, y ≤ x.val from fun _ m => m.1.2)
  have z : sSup T ∉ U := closure_minimal (show T ⊆ Uᶜ from fun _ m => m.2)
    o.isClosed_compl (csSup_mem_closure n b)
  obtain ⟨a,⟨l,r⟩,miss⟩ := not_subset.mp (fun h => z (safe _ h e))
  have ax := r.lt_of_ne (fun h => miss (h.symm ▸ x.property))
  let V := (Subtype.val : S → α) ⁻¹' Ioi a
  have c : IsClosed V := by
    have eq : V = (Subtype.val : S → α) ⁻¹' Ici a := by
      ext y
      exact (lt_iff_le_and_ne.trans (and_iff_left (show a ≠ y.val from
        fun e => miss (e.symm ▸ y.property))))
    rw [eq]
    exact isClosed_Ici.preimage continuous_subtype_val
  refine ⟨V,⟨c,isOpen_Ioi.preimage continuous_subtype_val⟩,ax,fun y m yx => by_contra fun no => ?_⟩
  exact (show a < y.val from m).not_ge ((le_csSup b (show y.val ∈ T from
    ⟨⟨y.property,yx⟩,no⟩)).trans l)

theorem clopen_line {S U : Set ℝ} (x : S) (o : IsOpen U)
    (inc : connectedComponentIn S x.val ⊆ U) :
    ∃ V : Set S, IsClopen V ∧ x ∈ V ∧ V ⊆ Subtype.val ⁻¹' U := by
  obtain ⟨A,c,a,h⟩ := left_of_open x o (fun y s l =>
    inc (isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr l) s
      (left_mem_Icc.mpr l)))
  obtain ⟨B,d,b,k⟩ := left_of_open (α := ℝᵒᵈ) (S := S) (U := U) x o
    (fun y s l => inc (isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr
      (show x.val ≤ y from l)) (show Icc x.val y ⊆ S from fun _ m => s ⟨m.2,m.1⟩)
      (right_mem_Icc.mpr l)))
  exact ⟨A ∩ B,c.inter d,⟨a,b⟩,fun y m => (le_total y.val x.val).elim (h y m.1) (k y m.2)⟩

theorem choose_on_components {ι : Type} {S : Set ℝ} (U : ι → Set ℝ) (o : ∀ i, IsOpen (U i))
    (has : ∀ x ∈ S, ∃ i, connectedComponentIn S x ⊆ U i) :
    ∃ f : S → ι, IsLocallyConstant f ∧ ∀ x, x.val ∈ U (f x) := by
  apply Continuation.clopen_choice (U := fun i => (Subtype.val : S → ℝ) ⁻¹' U i)
  intro x
  obtain ⟨v,ok⟩ := has x x.property
  exact ⟨v,clopen_line x (o _) ok⟩

theorem two_groups {S U V : Set ℝ} (u : IsOpen U) (v : IsOpen V)
    (ok : ∀ x ∈ S, connectedComponentIn S x ⊆ U ∨ connectedComponentIn S x ⊆ V) :
    ∃ W : Set S, IsClopen W ∧ W ⊆ Subtype.val ⁻¹' U ∧ Wᶜ ⊆ Subtype.val ⁻¹' V := by
  let A (i : Bool) := if i then U else V
  have o (i) : IsOpen (A i) := by cases i <;> simp [A,u,v]
  have c (x) (m : x ∈ S) : ∃ i, connectedComponentIn S x ⊆ A i :=
    (ok x m).elim (fun k => ⟨true,k⟩) (fun k => ⟨false,k⟩)
  obtain ⟨f,l,h⟩ := choose_on_components A o c
  refine ⟨f ⁻¹' {true},⟨isOpen_compl_iff.mp (l {true}ᶜ),l _⟩,?_,?_⟩
  · intro x m
    have q : f x = true := m
    simpa only [q,A,↓reduceIte,mem_preimage] using h x
  intro x m
  have q : f x = false := Bool.eq_false_iff.mpr m
  simpa [q,A] using h x

end
end Tame.Flow

end
