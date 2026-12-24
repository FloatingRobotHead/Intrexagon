module
public import Winding

@[expose] public section
namespace WeakSakuma.Terminal
open Set Function Module
noncomputable section

theorem connected_by_cuts {A : Type*} (R : A → A → Prop) (o : A)
    (cut : ∀ U : Set A, U.Nonempty → Uᶜ.Nonempty → ∃ i ∈ U, ∃ j ∉ U, R i j) :
    ∀ i, Relation.ReflTransGen R o i := by
  intro i
  by_contra h
  obtain ⟨x,hx,y,hy,e⟩ := cut {x | Relation.ReflTransGen R o x} ⟨o,.refl⟩ ⟨i,h⟩
  exact hy (Relation.ReflTransGen.tail hx e)

namespace Skeleton
variable {S : Skeleton}

def sidesOf (S : Skeleton) (t : Fin S.f) : Finset (Fin S.e) := {S.i t,S.j t,S.k t}

def Distinct (S : Skeleton) : Prop :=
  ∀ t, S.i t ≠ S.j t ∧ S.i t ≠ S.k t ∧ S.j t ≠ S.k t

theorem by_sides (h : S.Distinct) (x : Vec S.e) (t : Fin S.f) :
    S.d₁ x t = ∑ a ∈ S.sidesOf t, x a := by
  obtain ⟨a,b,c⟩ := h t
  change x (S.i t) + x (S.j t) + x (S.k t) = _
  simp [sidesOf,a,b,c,add_assoc]

theorem side_bit (h : S.Distinct) (a : Fin S.e) (t : Fin S.f) :
    S.d₁ (atom a) t = if a ∈ S.sidesOf t then 1 else 0 := by
  rw [by_sides h]
  simp [atom,Pi.basisFun_apply,Pi.single_apply]

end Skeleton
end
end WeakSakuma.Terminal
end
