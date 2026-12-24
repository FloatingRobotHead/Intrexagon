module
public import PieceFill

@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
noncomputable section

variable (S : Skeleton)

theorem fill_by {L : Finset (Fin S.f)} {P : Finset (Fin S.e)}
    (ex : S.ExactOn L (S.usedEdges L ∪ P))
    (cycle : ∀ z : Vec S.v, ∑ i ∈ P, S.d₀ z i = 0) :
    ∃ A ⊆ L, ∀ x : Vec S.e, (∑ t ∈ A, S.d₁ x t) = ∑ i ∈ P, x i := by
  let d : Vec S.e →ₗ[Bit] Bits L := LinearMap.pi fun t => (readBit t.val).comp S.d₁
  have bound : (∑ i ∈ P, readBit i) ∈ LinearMap.range d.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨z,hz⟩ := ex x (fun t ht => congrFun (LinearMap.mem_ker.mp hx) ⟨t,ht⟩)
    rw [LinearMap.sum_apply,← cycle z]
    exact Finset.sum_congr rfl fun i hi => (hz i (Finset.mem_union_right _ hi)).symm
  obtain ⟨φ,hφ⟩ := bound
  obtain ⟨A,rfl⟩ := dual_support φ
  refine ⟨A.map (Embedding.subtype _),?_,fun x => ?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    exact a.property
  have eq := DFunLike.congr_fun hφ x
  rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply] at eq
  rw [Finset.sum_map]
  exact eq

theorem simple_cap (tri : S.Triangles) (dis : S.Distinct) (ends : ∀ i, S.left i ≠ S.right i)
    {L : Finset (Fin S.f)} (thin : S.thin L) (P : Finset (Fin S.e)) (ne : P.Nonempty)
    (deg : ∀ v, (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
      (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 2)
    (simple : ∀ C ⊆ P, (∀ v, Even (C.filter fun i => S.left i = v ∨ S.right i = v).card) →
      C = ∅ ∨ C = P)
    (ex : S.ExactOn L (S.usedEdges L ∪ P)) :
    ∃ A ⊆ L, S.faceBoundary A = P ∧ S.dualConnected A ∧ S.free A ∧ S.thin A ∧ S.ExactOn A (S.usedEdges A) := by
  have cycle := (S.cycle_iff ends P).mpr fun v => by
    rcases deg v with h|h <;> rw [h] <;> decide
  obtain ⟨A,⟨sub,fill⟩,least⟩ := wellFounded_lt.has_min
    {A | A ⊆ L ∧ ∀ x : Vec S.e, (∑ t ∈ A, S.d₁ x t) = ∑ i ∈ P, x i}
    (S.fill_by ex cycle)
  have parity := S.fill_parity dis fill
  have narrow : S.thin A := fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (thin i)
  obtain ⟨i,hi⟩ := ne
  have odd := (parity i).mpr hi
  have free : S.free A := by
    refine ⟨i,?_⟩
    have h := Nat.odd_iff.mp odd
    have k := narrow i
    omega
  have con : S.dualConnected A := by
    refine ⟨(Finset.card_pos.mp odd.pos).mono (Finset.filter_subset _ _),?_⟩
    intro C pos lt
    obtain ⟨Q,eq,ev⟩ := S.boundary_even tri dis ends C
    by_contra no
    have outside : Q ⊆ P := by
      intro j hj
      obtain ⟨t,ht⟩ := Finset.card_pos.mp ((S.fill_parity dis eq j).mpr hj).pos
      obtain ⟨tc,ti⟩ := Finset.mem_filter.mp ht
      have same : (A.filter fun t => j ∈ S.sidesOf t) = C.filter fun t => j ∈ S.sidesOf t := by
        refine Finset.Subset.antisymm ?_ (Finset.filter_subset_filter _ lt.1)
        intro u hu
        obtain ⟨ua,ui⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Classical.byContradiction (fun h =>
          no ⟨j,t,tc,u,Finset.mem_sdiff.mpr ⟨ua,h⟩,ti,ui⟩),ui⟩
      rw [← parity,same]
      exact (S.fill_parity dis eq j).mpr hj
    rcases simple Q outside ev with zero|all
    · apply least (A \ C) ⟨Finset.sdiff_subset.trans sub,?_⟩ (Finset.sdiff_ssubset lt.1 pos)
      intro x
      rw [← fill x,← Finset.sum_sdiff lt.1,eq x,zero,Finset.sum_empty,add_zero]
    exact least C ⟨lt.1.trans sub,fun x => (eq x).trans (by rw [all])⟩ lt
  refine ⟨A,sub,?_,con,free,narrow,?_⟩
  · ext j
    simp only [faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,parity]
  apply S.exact_left (R := L \ A) tri dis
  · rw [Finset.union_sdiff_of_subset sub]
    intro x hx
    obtain ⟨z,hz⟩ := ex x hx
    exact ⟨z,fun i hi => hz i (Finset.mem_union_left _ hi)⟩
  intro C shared cycle x hx
  have inP : C ⊆ P := by
    have th : S.thin (A ∪ (L \ A)) := by rw [Finset.union_sdiff_of_subset sub]; exact thin
    intro j hj
    apply (parity j).mp
    rw [(S.shared_once Finset.disjoint_sdiff th (shared hj)).1]
    exact odd_one
  rcases simple C inP ((S.cycle_iff ends _).mp cycle) with h|h
  · rw [h,Finset.sum_empty]
  rw [h,← fill]
  exact Finset.sum_eq_zero hx

end
end WeakSakuma.Terminal.Skeleton
end
