module
public import VertexDual
public import BoundaryRank

@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

theorem link_euler {V X : Type} [Fintype V] (U : V → Set X) (W : Set V)
    (ex : ∀ v, CoversExact (linkFamily U v))
    (tet : ∀ v, ∃ s : Overlap U 4, v ∈ s.val)
    (pair : ∀ v : V, v ∉ W → ∀ t : Overlap U 3, v ∈ t.val →
      {s : Overlap U 4 | t.val ⊆ s.val}.ncard = 2) :
    2 * (Nat.card V : ℤ) - W.ncard ≤ 2 * Nat.card (Overlap U 2) -
      3 * Nat.card (Overlap U 3) + 4 * Nat.card (Overlap U 4) := by
  classical
  have each (v : V) : 2 - (if v ∈ W then (1:ℤ) else 0) ≤
      Nat.card (Overlap (linkFamily U v) 1) - Nat.card (Overlap (linkFamily U v) 2) +
      Nat.card (Overlap (linkFamily U v) 3) := by
    obtain ⟨s,hs⟩ := tet v
    obtain ⟨N⟩ := numbered (linkFamily U v) (fun i => i.property.2)
    let t := vertex_faces U v N ⟨s,hs⟩
    let i := N.sk.left (N.sk.i t)
    have bound := N.sk.exact_lower (N.nerve.exact_of_equiv N.v (ex v)) i
    rw [N.link_chi (fun i => i.property.2)]
    by_cases m : v ∈ W
    · rw [if_pos m]
      omega
    rw [if_neg m]
    have even (a : Fin N.sk.e) : Even (Finset.univ.filter fun b => a ∈ N.sk.sidesOf b).card := by
      obtain ⟨e,rfl⟩ := (vertex_edges U v N).surjective a
      rw [incident_count,pair v m e.val e.property]
      decide
    have pos := N.sk.closed_cycle N.tri N.dis even t
    omega
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  have w : (Finset.univ.filter (fun i => i ∈ W)).card = W.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_boole,w,Finset.sum_add_distrib,Finset.sum_sub_distrib] at all
  have one := sum_links U 1 (by decide)
  have two := sum_links U 2 (by decide)
  have three := sum_links U 3 (by decide)
  rw [one,two,three] at all
  rw [Nat.card_eq_fintype_card]
  norm_num at all ⊢
  simpa only [mul_comm (Fintype.card V : ℤ)] using all

end
end WeakSakuma.Terminal
end
