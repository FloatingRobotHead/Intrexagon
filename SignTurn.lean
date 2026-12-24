module
public import SignIdentity

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T S' T' : Finset V} {x y z : (V → ℝ) × (V → ℝ)}
    {u : Orientation V} {v : V → R3}

theorem shared_edge (gen : Generic W v)
    (ok : admissible K W S T) (hs : S.card = 3) (ht : T.card = 3)
    (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : S ≠ S')
    (hx : x ∈ facePair K v S T) (hx' : x ∈ facePair K v S' T') :
    T = T' ∧ ∃ i j k l, S = {i,j,k} ∧ S' = {i,j,l} ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l ∧ x.1 i ≠ 0 ∧ x.1 j ≠ 0 := by
  obtain ⟨k,hk,nk⟩ := Finset.not_subset.mp (fun sub =>
    diff (Finset.eq_of_subset_of_card_le sub (hs'.trans hs.symm).le))
  obtain ⟨left,right⟩ := left_zero gen ok hs ht hx hk (hx'.1.2 _ nk)
  have same : T = T' := Finset.eq_of_subset_of_card_le
    (fun i hi => by_contra fun n => right i hi (hx'.2.1.2 i n)) (ht'.trans ht.symm).le
  have sub : S.erase k ⊆ S' := by
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact by_contra fun h => left i mem ne (hx'.1.2 i h)
  have card : (S.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk,hs]
  obtain ⟨l,nl,el⟩ := Finset.exists_eq_insert_iff.mpr ⟨sub,by rw [card,hs']⟩
  obtain ⟨i,j,ij,er⟩ := Finset.card_eq_two.mp card
  have ek := Finset.insert_erase hk
  have kl : k ≠ l := fun h => nk (h.symm ▸ el ▸ Finset.mem_insert_self _ _)
  have support (a : V) (h : a ∈ S.erase k) : a ≠ k ∧ a ≠ l ∧ x.1 a ≠ 0 :=
    ⟨(Finset.mem_erase.mp h).1,fun e => nl (e ▸ h),
      left a (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1⟩
  rw [er] at ek el support
  rw [Finset.insert_comm,Finset.pair_comm] at ek el
  obtain ⟨ik,il,xi⟩ := support i (by simp)
  obtain ⟨jk,jl,xj⟩ := support j (by simp)
  exact ⟨same,i,j,k,l,ek.symm,el.symm,ij,ik,jk,il,jl,kl,xi,xj⟩

end
end WeakSakuma.Position
end
