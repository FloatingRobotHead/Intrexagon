module
public import PieceCells
public import PieceFill

@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem degree_even (A : Finset (Fin S.sk.f)) (v : V) :
    Even (((S.sk.faceBoundary A).filter fun i => v ∈ (S.E i).val).card) := by
  obtain ⟨j,rfl⟩ := S.v.surjective v
  obtain ⟨C,fill,even⟩ := S.sk.boundary_even S.tri S.dis S.nerve.distinct A
  have eq : S.sk.faceBoundary A = C := by
    ext i
    simp only [Skeleton.faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    exact S.sk.fill_parity S.dis fill i
  have filters : (C.filter fun i => S.v j ∈ (S.E i).val) =
      C.filter fun i => S.sk.left i = j ∨ S.sk.right i = j := by
    ext i
    simp only [Finset.mem_filter,S.ends,S.v.injective.eq_iff]
    exact and_congr_right fun _ => or_congr eq_comm eq_comm
  rw [eq,filters]
  exact even j

theorem boundary_used (A : Finset (Fin S.sk.f)) :
    S.sk.faceBoundary A ⊆ S.sk.usedEdges A := by
  intro i hi
  have p : Odd (A.filter fun t => i ∈ S.sk.sidesOf t).card := (Finset.mem_filter.mp hi).2
  obtain ⟨t,ht⟩ := Finset.card_pos.mp p.pos
  exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mp ht⟩

theorem border_union {L R : Finset (Fin S.sk.f)} (dis : Disjoint L R)
    (thin : S.sk.thin (L ∪ R)) :
    let J := S.sk.usedEdges L ∩ S.sk.usedEdges R
    S.sk.faceBoundary L ∩ S.sk.faceBoundary R = J ∧
      S.sk.faceBoundary (L ∪ R) = (S.sk.faceBoundary L ∪ S.sk.faceBoundary R) \ J := by
  have common : S.sk.faceBoundary L ∩ S.sk.faceBoundary R = S.sk.usedEdges L ∩ S.sk.usedEdges R := by
    refine Finset.Subset.antisymm (Finset.inter_subset_inter (S.boundary_used L)
      (S.boundary_used R)) ?_
    intro i hi
    obtain ⟨a,b⟩ := S.sk.shared_once dis thin hi
    simp [Skeleton.faceBoundary,a,b]
  refine ⟨common,?_⟩
  rw [← common]
  ext i
  have dj := Disjoint.mono
    (Finset.filter_subset (fun t => i ∈ S.sk.sidesOf t) L) (Finset.filter_subset (fun t => i ∈ S.sk.sidesOf t) R) dis
  simp only [Skeleton.faceBoundary,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union,
    Finset.mem_filter,Finset.mem_univ,true_and,Finset.filter_union,
    Finset.card_union_of_disjoint dj,Nat.odd_add,← Nat.not_odd_iff_even]
  tauto

end
end WeakSakuma.Terminal.Numbered
end
