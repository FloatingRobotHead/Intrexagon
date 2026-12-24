module
public import PairDirection
public import PairZeros

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower Topology Filter
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3}
    {K : Tower.Complex V} {S T : Finset V} {x a b : (V → ℝ) × (V → ℝ)}

omit [Fintype V] in
private theorem coord {i : V} (m : x ∈ segment ℝ a b) :
    x.1 i ∈ uIcc (a.1 i) (b.1 i) := by
  obtain ⟨s,t,u,w,p,rfl⟩ := m
  rw [← segment_eq_uIcc]
  exact ⟨s,t,u,w,p,rfl⟩

theorem pair_endpoints (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (eq : facePair K v S T = segment ℝ a b) :
    (x = a ∨ x = b) ↔ (∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0) := by
  have ha : a ∈ facePair K v S T := by rw [eq]; exact left_mem_segment ..
  have hb : b ∈ facePair K v S T := by rw [eq]; exact right_mem_segment ..
  constructor
  · intro e
    by_contra! full
    obtain ⟨z,hz,e'⟩ : ∃ z ∈ facePair K v S T, facePair K v S T = segment ℝ x z :=
      e.elim (fun h => ⟨b,hb,by rw [h,eq]⟩) (fun h => ⟨a,ha,by rw [h,eq,segment_symm]⟩)
    obtain ⟨i,hi,le⟩ := Finset.exists_le_of_sum_le (f := z.1) (g := x.1)
      (Finset.card_pos.mp (show 0 < S.card by rw [hs]; decide))
      ((K.mass_one _ hz.1).trans (K.mass_one _ hx.1).symm).le
    obtain ⟨y,hy,gt⟩ := grow gen ok hs ht hx hi (fun j m _ => full.1 j m) full.2
    have w := coord (i := i) (show y ∈ segment ℝ x z by rwa [← e'])
    exact gt.not_ge (by rw [uIcc_of_ge le] at w; exact w.2)
  have zero_end {S T : Finset V} {x a b : (V → ℝ) × (V → ℝ)}
      (ok : admissible K W S T) (s : S.card = 3) (t : T.card = 3)
      (hx : x ∈ facePair K v S T) (ha : a ∈ facePair K v S T) (hb : b ∈ facePair K v S T)
      (m : x ∈ segment ℝ a b) (z : ∃ i ∈ S, x.1 i = 0) : x = a ∨ x = b := by
    obtain ⟨i,hi,zero⟩ := z
    rcases mem_uIcc.mp (coord (i := i) m) with h|h
    · exact .inl (pair_eq gen ok s t hi hx ha ((zero.trans_le (K.nonneg _ ha.1.1 i)).antisymm h.1))
    exact .inr (pair_eq gen ok s t hi hx hb ((zero.trans_le (K.nonneg _ hb.1.1 i)).antisymm h.1))
  have m : x ∈ segment ℝ a b := by rwa [← eq]
  rintro (z|z)
  · exact zero_end ok hs ht hx ha hb m z
  refine Or.imp (fun e => Prod.swap_injective e) (fun e => Prod.swap_injective e) ?_
  apply zero_end ok.flip ht hs (flip_pair hx) (flip_pair ha) (flip_pair hb) _ z
  obtain ⟨s,t,u,v,w,rfl⟩ := m
  exact ⟨s,t,u,v,w,rfl⟩

theorem pair_not_singleton (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (eq : facePair K v S T = segment ℝ a a) : False := by
  have ha : a ∈ facePair K v S T := by rw [eq]; exact left_mem_segment ..
  have all : ∀ x ∈ facePair K v S T, x = a := by simp [eq,segment_same]
  rcases (pair_endpoints gen ok hs ht ha eq).mp (.inl rfl) with ⟨i,hi,z⟩|⟨i,hi,z⟩
  · obtain ⟨l,r⟩ := left_zero gen ok hs ht ha hi z
    obtain ⟨y,hy,lt⟩ := grow gen ok hs ht ha hi l r
    exact lt.ne (congrArg (fun t => t.1 i) (all _ hy).symm)
  obtain ⟨l,r⟩ := left_zero gen ok.flip ht hs (flip_pair ha) hi z
  obtain ⟨y,hy,lt⟩ := grow gen ok.flip ht hs (flip_pair ha) hi l r
  exact lt.ne (congrArg (fun t => t.2 i) (all _ (flip_pair hy)).symm)

end
end WeakSakuma.Position
end
