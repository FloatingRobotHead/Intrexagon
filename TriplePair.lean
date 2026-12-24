module
public import DoubleBlocks

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V}

omit [Fintype V] in
theorem three_at [DecidableEq V] (hc : S.card = 3) {i : V} (hi : i ∈ S) :
    ∃ j k, j ≠ i ∧ j ≠ k ∧ i ≠ k ∧ S = {j,i,k} := by
  obtain ⟨j,k,jk,eq⟩ := Finset.card_eq_two.mp
    (show (S.erase i).card = 2 by rw [Finset.card_erase_of_mem hi,hc])
  have ne : i ∉ ({j,k} : Finset V) := eq ▸ Finset.notMem_erase _ _
  simp at ne
  exact ⟨j,k,Ne.symm ne.1,jk,ne.2,by
    rw [Finset.insert_comm,← eq,Finset.insert_erase hi]⟩

theorem combine_sub (v : V → R3) (x y : V → ℝ) :
    combine v (x-y) = combine v x - combine v y := by
  simp [combine,sub_smul,Finset.sum_sub_distrib]

theorem combine_base [DecidableEq V] {x : V → ℝ} {a : V}
    (sum : ∑ i, x i = 0) (off : supported (insert a S) x) (v : V → R3) :
    combine v x = ∑ i ∈ S, x i • (v i - v a) := by
  have rest (i : V) (_ : i ∈ Finset.univ) (h : i ∉ S) : x i • (v i - v a) = 0 := by
    by_cases e : i = a
    · rw [e,sub_self,smul_zero]
    rw [off i (by simp [e,h]),zero_smul]
  rw [Finset.sum_subset (Finset.subset_univ S) rest]
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum,zero_smul,sub_zero,combine]

theorem mass_ext [DecidableEq V] {p q : V → ℝ} {a : V}
    (sum : ∑ i, (p - q) i = 0) (off : supported (insert a S) (p - q))
    (same : ∀ i ∈ S, p i = q i) : p = q := by
  have z (i : V) (h : i ≠ a) : (p-q) i = 0 := by
    by_cases hi : i ∈ S
    · exact sub_eq_zero.mpr (same i hi)
    exact off i (by simp [h,hi])
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun i _ => z i)] at sum
  exact sub_eq_zero.mp (funext fun i => (eq_or_ne i a).elim (fun e => e.symm ▸ sum) (z i))

theorem core_diff {p q : V → ℝ} (hp : p ∈ K.core S) (hq : q ∈ K.core S) :
    (∑ i, (q-p) i = 0) ∧ supported S (q-p) := by
  refine ⟨?_,fun i hi => sub_eq_zero.mpr ((hq.2 _ hi).trans (hp.2 _ hi).symm)⟩
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,K.total _ hq.1,K.total _ hp.1,sub_self]

theorem displacement [DecidableEq V] (v : V → R3) {i j k : V}
    (jk : j ≠ k) {p q : V → ℝ} (hp : p ∈ K.core {i,j,k}) (hq : q ∈ K.core {i,j,k}) :
    combine v q - combine v p = (q j - p j) • (v j - v i) + (q k - p k) • (v k - v i) := by
  obtain ⟨sum,off⟩ := core_diff hp hq
  rw [← combine_sub,combine_base sum off]
  simp [jk]

theorem Generic.edge_plane [DecidableEq V] (gen : Generic W v) {a b c i j : V}
    (ok : admissible K W S {a,b,c}) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    vol (v b - v a) (v c - v a) (v j - v i) ≠ 0 := by
  obtain ⟨_,_,ws,wt,dis⟩ := ok
  have far {l m : V} (hl : l ∈ S) (hm : m ∈ ({a,b,c} : Finset V)) :
      l ≠ m := fun e => Finset.disjoint_left.mp dis hl (e.symm ▸ hm)
  have fa : a ≠ b ∧ a ≠ c ∧ a ≠ j := ⟨ab,ac,(far hj (by simp)).symm⟩
  exact gen ⟨b,c,j,a,a,i,wt (by simp),wt (by simp),ws hj,bc,
    (far hj (by simp)).symm,(far hj (by simp)).symm,fa,fa,
    far hi (by simp),far hi (by simp),ij⟩

theorem pair_eq (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) {i : V} (hi : i ∈ S)
    {x y} (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (same : x.1 i = y.1 i) : x = y := by
  classical
  obtain ⟨j,k,ji,jk,ik,rfl⟩ := three_at hs hi
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp ht
  have det := gen.edge_plane (i := j) (j := k) ok (by simp) (by simp) jk ab ac bc
  obtain ⟨xs,xt,xe⟩ := hx
  obtain ⟨ys,yt,ye⟩ := hy
  have e := displacement v ik ys xs
  rw [same,sub_self,zero_smul,zero_add,xe,ye,displacement v bc yt xt] at e
  obtain ⟨sb,sc,sk⟩ := transverse_zero det (sub_eq_zero.mpr e).symm
  obtain ⟨ms,os⟩ := core_diff ys xs
  obtain ⟨mt,ot⟩ := core_diff yt xt
  apply Prod.ext (mass_ext ms os ?_) (mass_ext mt ot ?_)
  · simp [same,sub_eq_zero.mp sk]
  · simp [sub_eq_zero.mp sb,sub_eq_zero.mp sc]

end
end WeakSakuma.Position
end
