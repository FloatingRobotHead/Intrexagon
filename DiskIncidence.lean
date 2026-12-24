module
public import DiskEdges
public import Coherent

@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function DiskEdge
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (K : Tower.Complex V)

theorem disk_pair (coord : StandardDisk ≃ₜ ↥K.points)
    {u : Position.Orientation V} (coh : u.Coherent K)
    (z : StandardDisk) (hz : ‖z.val‖ < 1) (supp : Finset V)
    (hs : ∀ i, i ∈ supp ↔ (coord z).val i ≠ 0) (card : supp.card = 2) :
    {S : Finset V | S.card = 3 ∧ supp ⊆ S ∧ ∃ x ∈ K.points, ∀ i ∈ S, x i ≠ 0}.ncard = 2 := by
  obtain ⟨i,j,ij,e⟩ := Finset.card_eq_two.mp card
  have h (k) : (coord z).val k ≠ 0 ↔ k = i ∨ k = j := by simp [← hs,e]
  obtain ⟨a,ha,b,hb,ab⟩ := two_wings coord (coord z) (by simpa using hz) i j ij h
  have pres (k) (hk : k ∈ wings K i j) : Position.present K {i,j,k} := by
    obtain ⟨x,hi,hj,hk⟩ := hk.2.2
    exact ⟨_,x.property,by simp [hi,hj,hk]⟩
  have opp {k l : V} (hk : k ∈ wings K i j) (hl : l ∈ wings K i j) (ne : k ≠ l) :
      u.mag i j k * u.mag i j l < 0 :=
    coh.adj ij hk.1.symm hk.2.1.symm hl.1.symm hl.2.1.symm ne (pres k hk) (pres l hl)
  have only (k) (hk : k ∈ wings K i j) : k = a ∨ k = b := by
    by_contra! ne
    have pos := mul_pos_of_neg_of_neg (opp hk ha ne.1) (opp hk hb ne.2)
    rw [mul_mul_mul_comm] at pos
    exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (opp ha hb ab).le)
  have off (k) (hk : k ∈ wings K i j) : k ∉ supp := by simp [e,hk.1,hk.2.1]
  have face (k) (hk : k ∈ wings K i j) : (insert k supp).card = 3 ∧
      supp ⊆ insert k supp ∧ Position.present K (insert k supp) := by
    refine ⟨by rw [Finset.card_insert_of_notMem (off k hk),card],Finset.subset_insert _ _,?_⟩
    rw [e,Finset.insert_comm,Finset.pair_comm k j]
    exact pres k hk
  refine Set.ncard_eq_two.mpr ⟨insert a supp,insert b supp,?_,Set.ext fun S => ?_⟩
  · intro eq
    have m := Finset.mem_insert_self a supp
    rw [eq,Finset.mem_insert] at m
    exact (m.elim ab (off a ha))
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨c,sub,x,hx,p⟩
    obtain ⟨k,n,rfl⟩ := Finset.exists_eq_insert_iff.mpr ⟨sub,by rw [card,c]⟩
    have miss : k ≠ i ∧ k ≠ j := by simpa [e] using n
    rcases only k ⟨miss.1,miss.2,⟨x,hx⟩,p i (sub (by simp [e])),p j (sub (by simp [e])),
      p k (Finset.mem_insert_self _ _)⟩ with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  rintro (rfl|rfl)
  · exact face a ha
  exact face b hb

end
end WeakSakuma.Tower.Complex
end
