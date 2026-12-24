module
public import CellIntersection

@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function Simplicial
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem triangle_edges {t : Fin S.sk.f} {i : Fin S.sk.e} (hi : i ∈ S.sk.sidesOf t) :
    ∃ (a b c : V) (j k : Fin S.sk.e), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.T t).val = {a,b,c} ∧
      (S.E i).val = {b,c} ∧ (S.E j).val = {a,b} ∧ (S.E k).val = {a,c} ∧ j ≠ k ∧
      S.sk.sidesOf t = {i,j,k} := by
  have sub := (S.sides i t).mp hi
  obtain ⟨b,c,bc,e⟩ := Finset.card_eq_two.mp (S.E i).property.1
  obtain ⟨a,ha,ai⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (S.E i).val.card < (S.T t).val.card by
      rw [(S.E i).property.1,(S.T t).property.1]; decide)
  have ⟨ab,ac⟩ : a ≠ b ∧ a ≠ c := by simpa [e] using ai
  rw [e,Finset.insert_subset_iff,Finset.singleton_subset_iff] at sub
  obtain ⟨j,f⟩ := S.face_pair ab ha sub.1
  obtain ⟨k,g⟩ := S.face_pair ac ha sub.2
  have jk : j ≠ k := by
    rintro rfl
    have h : b ∈ (S.E j).val := by simp [f]
    simp [g,ab.symm,bc] at h
  refine ⟨a,b,c,j,k,ab,ac,bc,?_,e,f,g,jk,?_⟩
  · exact (Finset.eq_of_subset_of_card_le
      (show ({a,b,c} : Finset V) ⊆ (S.T t).val by simp [Finset.insert_subset_iff,ha,sub])
      ((S.T t).property.1.trans_le (Finset.card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩).ge)).symm
  have ij : i ≠ j := fun eq => ai (by rw [eq,f]; simp)
  have ik : i ≠ k := fun eq => ai (by rw [eq,g]; simp)
  refine (Finset.eq_of_subset_of_card_le ?_ (Finset.card_le_three.trans
    (Finset.card_eq_three.mpr ⟨_,_,_,ij,ik,jk,rfl⟩).ge)).symm
  exact Finset.insert_subset_iff.mpr ⟨hi,Finset.insert_subset_iff.mpr
    ⟨(S.sides j t).mpr (by simp [f,Finset.insert_subset_iff,ha,sub]),
      Finset.singleton_subset_iff.mpr ((S.sides k t).mpr (by simp [g,Finset.insert_subset_iff,ha,sub]))⟩⟩

private theorem tips_eq {J : Finset (Fin S.sk.e)} {b c : V}
    (one : ∀ v, (J.filter fun i => v ∈ (S.E i).val).card = 1 ↔ v = b ∨ v = c) :
    S.tips J = Simplicial.ends b c := by
  ext s
  simp [tips,one,Simplicial.ends,and_or_left,exists_or]

private theorem single_seam {i : Fin S.sk.e} {a b c : V} (edge : (S.E i).val = {b,c}) :
    S.lines {i} = seamCells false a b c ∧ S.tips {i} = Simplicial.ends b c := by
  constructor
  · ext s
    simp [lines,seamCells,line,edge]
  apply S.tips_eq
  intro v
  by_cases h : v = b ∨ v = c <;> simp [Finset.filter_singleton,edge,h]

private theorem pair_seam {i j : Fin S.sk.e} (ne : i ≠ j) {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : (S.E i).val = {a,b}) (f : (S.E j).val = {a,c}) :
    S.lines {i,j} = seamCells true a b c ∧ S.tips {i,j} = Simplicial.ends b c := by
  constructor
  · ext s
    simp [lines,seamCells,line,e,f,and_or_left]
  apply S.tips_eq
  intro v
  by_cases va : v = a
  · subst v
    simp [Finset.filter_insert,Finset.filter_singleton,e,f,ne,ab,ac]
  by_cases vb : v = b
  · subst v
    simp [Finset.filter_insert,Finset.filter_singleton,e,f,ab.symm,bc]
  by_cases vc : v = c
  · subst v
    simp [Finset.filter_insert,Finset.filter_singleton,e,f,ac.symm,bc.symm]
  simp [Finset.filter_insert,Finset.filter_singleton,e,f,va,vb,vc]

theorem cell_seam (J : Finset (Fin S.sk.e)) (t : Fin S.sk.f) (ne : J.Nonempty)
    (sub : J ⊆ S.sk.sidesOf t) (small : J.card ≤ 2) :
    ∃ (legs : Bool) (a b c : V), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.T t).val = {a,b,c} ∧
      S.lines J = Simplicial.seamCells legs a b c ∧ S.tips J = Simplicial.ends b c := by
  obtain ⟨i,hi,choice⟩ : ∃ i ∈ S.sk.sidesOf t, J = {i} ∨ i ∉ J ∧ J.card = 2 := by
    by_cases one : J.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
      exact ⟨i,sub (Finset.mem_singleton_self i),Or.inl rfl⟩
    obtain ⟨u,v,w⟩ := S.dis t
    have size : (S.sk.sidesOf t).card = 3 := Finset.card_eq_three.mpr ⟨_,_,_,u,v,w,rfl⟩
    obtain ⟨i,h,n⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_lt
      (show 2 < (S.sk.sidesOf t).card from size.symm ▸ Nat.lt_succ_self 2))
    exact ⟨i,h,Or.inr ⟨n,le_antisymm small (lt_of_le_of_ne (Finset.card_pos.mpr ne)
      (Ne.symm one))⟩⟩
  obtain ⟨a,b,c,j,k,ab,ac,bc,tr,e,f,g,jk,s⟩ := S.triangle_edges hi
  rcases choice with rfl|⟨out,two⟩
  · exact ⟨false,a,b,c,ab,ac,bc,tr,S.single_seam e⟩
  have eq : J = {j,k} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [two,Finset.card_pair jk])
    intro l hl
    have m := sub hl
    rw [s,Finset.mem_insert] at m
    exact m.resolve_left (fun eq => out (eq ▸ hl))
  rw [eq]
  exact ⟨true,a,b,c,ab,ac,bc,tr,S.pair_seam jk ab ac bc f g⟩

end
end WeakSakuma.Terminal.Numbered
end
