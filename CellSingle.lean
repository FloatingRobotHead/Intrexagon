module
public import CellSeam

@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function Simplicial
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem single_boundary (t : Fin S.sk.f) : S.sk.faceBoundary {t} = S.sk.sidesOf t := by
  ext i
  by_cases h : i ∈ S.sk.sidesOf t <;> simp [Skeleton.faceBoundary,Finset.filter_singleton,h]

theorem cell_single (t : Fin S.sk.f) :
    S.regular {t} ∧ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.T t).val = {a,b,c} ∧
      S.cells {t} = face a b c ∧ S.border {t} = rimCells a b c := by
  let i := S.sk.i t
  obtain ⟨a,b,c,j,k,ab,ac,bc,labels,e,f,g,_,edges⟩ :=
    S.triangle_edges (show i ∈ S.sk.sidesOf t by simp [Skeleton.sidesOf,i])
  refine ⟨?_,a,b,c,ab,ac,bc,labels,?_,?_⟩
  · intro v
    rw [S.single_boundary,edges]
    have miss : ∃ l ∈ ({i,j,k} : Finset _), v ∉ (S.E l).val := by
      by_cases va : v = a
      · exact ⟨i,by simp,by simp [e,va,ab,ac]⟩
      by_cases vb : v = b
      · exact ⟨k,by simp,by simp [g,vb,ab.symm,bc]⟩
      exact ⟨j,by simp,by simp [f,va,vb]⟩
    obtain ⟨l,h,n⟩ := miss
    exact Nat.le_of_lt_succ ((Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)
      |>.mpr ⟨l,h,fun m => n (Finset.mem_filter.mp m).2⟩)).trans_le Finset.card_le_three)
  · ext s
    simp [cells,face,labels]
  rw [border,S.single_boundary,edges]
  ext s
  simp [lines,e,f,g,rimCells,line,and_or_left,or_assoc,or_comm]

end
end WeakSakuma.Terminal.Numbered
end
