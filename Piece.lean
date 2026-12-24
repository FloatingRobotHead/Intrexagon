module
public import FaceBoundary
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
open scoped Classical
noncomputable section
variable (S : Skeleton) (A : Finset (Fin S.f))

def usedEdges := A.biUnion S.sidesOf
def usedVertices := (S.usedEdges A).biUnion fun e => {S.left e, S.right e}

def ExactOn (E : Finset (Fin S.e)) : Prop :=
  ∀ x : Vec S.e, (∀ t ∈ A, S.d₁ x t = 0) → ∃ z, ∀ i ∈ E, S.d₀ z i = x i
def dualConnected : Prop := A.Nonempty ∧ ∀ C : Finset (Fin S.f), C.Nonempty → C ⊂ A →
    ∃ i t, t ∈ C ∧ ∃ u ∈ A \ C, i ∈ S.sidesOf t ∧ i ∈ S.sidesOf u
def thin : Prop := ∀ i : Fin S.e, (A.filter fun t => i ∈ S.sidesOf t).card ≤ 2
def free : Prop := ∃ i : Fin S.e, (A.filter fun t => i ∈ S.sidesOf t).card = 1
end
end WeakSakuma.Terminal.Skeleton
end
