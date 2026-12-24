module
public import TriplePair

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V} {x : (V → ℝ) × (V → ℝ)}

theorem admissible.flip (ok : admissible K W S T) : admissible K W T S := by
  obtain ⟨s,t,a,b,d⟩ := ok
  exact ⟨t,s,b,a,d.symm⟩

theorem flip_pair (hx : x ∈ facePair K v S T) : x.swap ∈ facePair K v T S :=
  ⟨hx.2.1,hx.1,hx.2.2.symm⟩

theorem left_zero (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    {i : V} (hi : i ∈ S) (zx : x.1 i = 0) :
    (∀ j ∈ S, j ≠ i → x.1 j ≠ 0) ∧ (∀ j ∈ T, x.2 j ≠ 0) := by
  classical
  obtain ⟨_,_,ws,wt,dis⟩ := ok
  have ns {a : V} (ha : a ∈ S) : a ∉ T := Finset.disjoint_left.mp dis ha
  have nt {a : V} (ha : a ∈ T) : a ∉ S := Finset.disjoint_left.mp dis.symm ha
  have mass : ∑ j, (x.1 - x.2) j = 0 := by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,K.total _ hx.1.1,K.total _ hx.2.1.1,sub_self]
  obtain ⟨k,_,pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((K.total _ hx.1.1).trans_ne one_ne_zero)
  have kS : k ∈ S := by_contra fun h => pos (hx.1.2 _ h)
  have diff : x.1 ≠ x.2 := fun e => pos ((congrFun e k).trans (hx.2.1.2 k (ns kS)))
  have unique (j : V) (hj : j ∈ S ∪ T) (ji : j ≠ i) (z : x.1 j = x.2 j) : False := by
    let F := ((S ∪ T).erase i).erase j
    have hF : F.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ji,hj⟩),
        Finset.card_erase_of_mem (Finset.mem_union_left _ hi),Finset.card_union_of_disjoint dis,hs,ht]
    have sub : (F : Set V) ⊆ W := by
      intro l hl
      exact (Finset.mem_union.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).elim
        (fun a => ws a) (fun b => wt b)
    have erase {L : Finset V} (off : supported L (x.1 - x.2)) {l : V} (zero : x.1 l = x.2 l) :
        supported (L.erase l) (x.1 - x.2) := by
      intro m hm
      rcases eq_or_ne m l with rfl|ne
      · exact sub_eq_zero.mpr zero
      exact off m (fun h => hm (Finset.mem_erase.mpr ⟨ne,h⟩))
    have all : supported (S ∪ T) (x.1 - x.2) := fun l out =>
      sub_eq_zero.mpr ((hx.1.2 _ (fun h => out (Finset.mem_union_left _ h))).trans
        (hx.2.1.2 _ (fun h => out (Finset.mem_union_right _ h))).symm)
    have off : supported F (x.1 - x.2) := erase (erase all (zx.trans (hx.2.1.2 _ (ns hi)).symm)) z
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := Finset.card_eq_four.mp hF
    rw [eq] at off sub
    have base := And.intro ab (And.intro ac ad)
    have det : vol (v b-v a) (v c-v a) (v d-v a) ≠ 0 :=
      gen ⟨b,c,d,a,a,a,sub (by simp),sub (by simp),sub (by simp),bc,bd,cd,base,base,base⟩
    have e := combine_base mass off v
    rw [combine_sub,hx.2.2,sub_self,Finset.sum_insert (by simp [bc,bd]),
      Finset.sum_pair cd,← add_assoc,← sub_neg_eq_add,← neg_smul] at e
    obtain ⟨b0,c0,d0⟩ := transverse_zero det e
    apply diff
    apply mass_ext mass off
    simp [sub_eq_zero.mp (show x.1 b - x.2 b = 0 from b0),
      sub_eq_zero.mp (show x.1 c - x.2 c = 0 from c0),
      sub_eq_zero.mp (show x.1 d - x.2 d = 0 from neg_eq_zero.mp d0)]
  exact ⟨fun j h n z => unique j (Finset.mem_union_left _ h) n (z.trans (hx.2.1.2 _ (ns h)).symm),
    fun j h z => unique j (Finset.mem_union_right _ h) (fun e => ns hi (e ▸ h))
      ((hx.1.2 _ (nt h)).trans z.symm)⟩

end
end WeakSakuma.Position
end
