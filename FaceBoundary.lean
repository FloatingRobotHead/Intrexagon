module
public import EdgeCycle

@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton)

def faceBoundary (B : Finset (Fin S.f)) : Finset (Fin S.e) :=
  Finset.univ.filter fun i => Odd (B.filter fun t => i ∈ S.sidesOf t).card

theorem boundary_sum (distinct : S.Distinct) (B : Finset (Fin S.f)) (x : Vec S.e) :
    (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ S.faceBoundary B, x i := by
  obtain ⟨A,eq⟩ := dual_support (S.d₁.dualMap (∑ t ∈ B, readBit t))
  have fill (y : Vec S.e) : (∑ t ∈ B, S.d₁ y t) = ∑ i ∈ A, y i := by
    have h := DFunLike.congr_fun eq y
    rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply] at h
    exact h
  have edges : S.faceBoundary B = A := by
    ext i
    simp only [faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    exact S.fill_parity distinct fill i
  rw [edges,fill]

theorem cycle_iff (ends : ∀ i, S.left i ≠ S.right i) (C : Finset (Fin S.e)) :
    (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) ↔
      ∀ v, Even (C.filter fun i => S.left i = v ∨ S.right i = v).card := by
  let g := S.d₀.dualMap (∑ i ∈ C, readBit i)
  have eval (z) : g z = ∑ i ∈ C, S.d₀ z i := by
    unfold g
    rw [LinearMap.dualMap_apply,LinearMap.sum_apply]
    rfl
  have test : (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) ↔ ∀ v, g (atom v) = 0 := by
    refine ⟨fun p v => (eval _).trans (p _),fun h z => ?_⟩
    have e : g = 0 := (Pi.basisFun Bit (Fin S.v)).ext h
    rw [← eval,e]
    rfl
  rw [test]
  refine forall_congr' fun v => ?_
  have inc (i : Fin S.e) : S.d₀ (atom v) i =
      if S.left i = v ∨ S.right i = v then 1 else 0 := by
    change atom v (S.left i) + atom v (S.right i) = _
    by_cases h : S.left i = v
    · have ne : S.right i ≠ v := fun e => ends i (h.trans e.symm)
      simp [atom,Pi.basisFun_apply,h,ne]
    simp [atom,Pi.basisFun_apply,Pi.single_apply,h]
  rw [eval,Nat.even_iff,← ZMod.val_natCast]
  simp only [inc,Finset.sum_boole]
  exact (ZMod.val_eq_zero _).symm

theorem boundary_even (tri : S.Triangles) (distinct : S.Distinct)
    (dis : ∀ i, S.left i ≠ S.right i) (B : Finset (Fin S.f)) :
    ∃ A : Finset (Fin S.e), (∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) ∧
      ∀ v, Even (A.filter (fun i => S.left i = v ∨ S.right i = v)).card := by
  refine ⟨S.faceBoundary B,S.boundary_sum distinct B,(S.cycle_iff dis _).mp ?_⟩
  intro z
  have zero := LinearMap.mem_ker.mp (S.complex tri ⟨z,rfl⟩)
  simp only [← S.boundary_sum distinct,zero,Pi.zero_apply,Finset.sum_const_zero]

end
end WeakSakuma.Terminal.Skeleton
end
