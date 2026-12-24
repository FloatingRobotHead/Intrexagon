module
public import BoundaryRank

@[expose] public section
namespace WeakSakuma.Terminal
open Function Set Module
noncomputable section
attribute [-instance] AddSubgroupClass.instZModModule
variable {I : Type} [Fintype I] {S B : Skeleton}

structure RelativeRows (S B : Skeleton) (I : Type) [Fintype I] where
  rows : Vec S.f →ₗ[Bit] Bits I
  bd : Vec S.f →ₗ[Bit] Vec B.f
  onto : Surjective bd
  cycles : ∀ x, rows (S.d₁ x) = 0
  chain : ∀ x, ∃ y, bd (S.d₁ x) = B.d₁ y
  constant : ∀ w : I → Bit, (∀ i j, (∃ t : Fin S.f, rows (atom t) = atom i + atom j ∧
    bd (atom t) = 0) → w i = w j) → ∀ i j, w i = w j

namespace RelativeRows
variable (A : RelativeRows S B I)
abbrev Chains (B : Skeleton) (I : Type) := Dual Bit (Bits I) × LinearMap.ker B.d₁.dualMap

def combine : Chains B I →ₗ[Bit] Dual Bit (Vec S.f) :=
  A.rows.dualMap.coprod (A.bd.dualMap.comp (LinearMap.ker B.d₁.dualMap).subtype)

theorem image : LinearMap.range A.combine ≤ LinearMap.ker S.d₁.dualMap := by
  rintro _ ⟨⟨u,v⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  change u (A.rows (S.d₁ x)) + v.val (A.bd (S.d₁ x)) = 0
  obtain ⟨y,eq⟩ := A.chain x
  rw [A.cycles,eq,map_zero,zero_add]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp v.property) y

theorem common (a : LinearMap.ker A.combine) (i j : I) :
    a.val.1 (atom i) = a.val.1 (atom j) := by
  refine A.constant (fun i => a.val.1 (atom i)) ?_ i j
  rintro k l ⟨t,eq,no⟩
  have h : a.val.1 (A.rows (atom t)) + a.val.2.val (A.bd (atom t)) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp a.property) _
  rw [eq,no,map_zero,add_zero,map_add] at h
  exact cancel_bit h

theorem kernel [Nonempty I] : finrank Bit (LinearMap.ker A.combine) ≤ 1 := by
  let i := Classical.arbitrary I
  let ev : LinearMap.ker A.combine →ₗ[Bit] Bit :=
    { toFun := fun a => a.val.1 (atom i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Injective ev := by
    intro a b e
    have first : a.val.1 = b.val.1 := (Pi.basisFun Bit I).ext fun j =>
      (A.common a j i).trans (e.trans (A.common b i j))
    have second (x : LinearMap.ker A.combine) :
        A.bd.dualMap x.val.2.val = - A.rows.dualMap x.val.1 :=
      eq_neg_of_add_eq_zero_right (LinearMap.mem_ker.mp x.property)
    refine Subtype.ext (Prod.ext first (Subtype.ext
      (LinearMap.dualMap_injective_of_surjective A.onto ?_)))
    rw [second,second,first]
  simpa using LinearMap.finrank_le_finrank_of_injective inj

include A in
theorem lower [Nonempty I] (ex : S.AllExact) (ne : Nonempty (Fin S.v)) :
    (B.b₂ : ℤ) ≤ S.chi - Nat.card I := by
  obtain ⟨i⟩ := ne
  have rank := LinearMap.finrank_range_add_finrank_ker (K := Bit) (V := Chains B I) (V₂ := Dual Bit (Vec S.f)) A.combine
  change _ + _ = finrank Bit (Dual Bit (Bits I) × LinearMap.ker B.d₁.dualMap) at rank
  haveI : Module.Free Bit ↥B.d₁.dualMap.ker :=
    Module.Free.of_divisionRing Bit ↥B.d₁.dualMap.ker
  have prod := Module.finrank_prod (R := Bit) (M := Dual Bit (Bits I)) (M' := ↥B.d₁.dualMap.ker)
  erw [prod,Subspace.dual_finrank_eq,finrank_pi] at rank
  have le : finrank Bit (LinearMap.range A.combine) ≤ S.b₂ := Submodule.finrank_mono A.image
  have one := A.kernel
  have e := S.exact_lower ex i
  rw [Nat.card_eq_fintype_card]
  change _ + _ = _ + B.b₂ at rank
  omega

end RelativeRows
end
end WeakSakuma.Terminal
end
