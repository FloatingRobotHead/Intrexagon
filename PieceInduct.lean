module
public import PieceFill
public import BoundaryRank

@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
open scoped Classical
noncomputable section

variable (S : Skeleton) {X : Type} {U : Fin S.v → Set X}

private theorem no_short_cycle (nerve : S.Nerve U) (C : Finset (Fin S.e))
    (few : C.card ≤ 2) (cycle : ∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) : C = ∅ := by
  by_contra nonempty
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
  have even := (S.cycle_iff nerve.distinct C).mp cycle
  have all (v) (h : S.left i = v ∨ S.right i = v) :
      C.filter (fun a => S.left a = v ∨ S.right a = v) = C := by
    have pos : 0 < (C.filter (fun a => S.left a = v ∨ S.right a = v)).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
    obtain ⟨k,eq⟩ := even v
    exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have left := all (S.left i) (.inl rfl)
  have right := all (S.right i) (.inr rfl)
  have one : C = {i} := by
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hi)
    intro j hj
    have l := (Finset.mem_filter.mp (left.symm ▸ hj)).2
    have r := (Finset.mem_filter.mp (right.symm ▸ hj)).2
    apply Finset.mem_singleton.mpr
    apply nerve.unique (u := S.left i) (v := S.right i) _ (.inl ⟨rfl,rfl⟩)
    have ne := nerve.distinct i
    unfold Ends
    grind
  have h := even (S.left i)
  rw [left,one,Finset.card_singleton] at h
  exact (by decide : ¬Even 1) h

private theorem cut_exact (nerve : S.Nerve U) (tri : S.Triangles) (dis : S.Distinct)
    {L R : Finset (Fin S.f)} (ex : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R)))
    (few : (S.usedEdges L ∩ S.usedEdges R).card ≤ 2) :
    S.ExactOn L (S.usedEdges L) := by
  apply S.exact_left tri dis ex
  intro C h cyc x _
  rw [S.no_short_cycle nerve C ((Finset.card_le_card h).trans few) cyc,Finset.sum_empty]

private theorem constant_on (tri : S.Triangles) {A : Finset (Fin S.f)} (con : S.dualConnected A)
    (z : Vec S.v) (zero : ∀ i ∈ S.usedEdges A, S.d₀ z i = 0)
    {v w} (hv : v ∈ S.usedVertices A) (hw : w ∈ S.usedVertices A) : z v = z w := by
  let color (t) := z (S.left (S.i t))
  have edge (i) (h : i ∈ S.usedEdges A) : z (S.left i) = z (S.right i) :=
    (eq_neg_of_add_eq_zero_left (show z (S.left i) + z (S.right i) = 0 from zero i h)).trans
      (ZMod.neg_eq_self_mod_two _)
  have same (t) (ht : t ∈ A) (i) (h : i ∈ S.sidesOf t) : color t = z (S.left i) :=
    S.triangle_constant_on tri (fun j hj => edge j (Finset.mem_biUnion.mpr ⟨t,ht,hj⟩)) h
  have hit (v) (h : v ∈ S.usedVertices A) : ∃ t ∈ A, color t = z v := by
    obtain ⟨i,hi,p⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t,ht,q⟩ := Finset.mem_biUnion.mp hi
    refine ⟨t,ht,?_⟩
    rw [same t ht i q]
    rcases Finset.mem_insert.mp p with rfl|p
    · rfl
    rw [Finset.mem_singleton.mp p,edge i hi]
  obtain ⟨t,ht,et⟩ := hit _ hv
  obtain ⟨u,hu,eu⟩ := hit _ hw
  by_contra bad
  let C := A.filter (fun t => color t = z v)
  have sub : C ⊂ A := ⟨Finset.filter_subset _ _,fun h =>
    bad ((Finset.mem_filter.mp (h hu)).2.symm.trans eu)⟩
  obtain ⟨i,a,ha,b,hb,ia,ib⟩ := con.2 C ⟨t,Finset.mem_filter.mpr ⟨ht,et⟩⟩ sub
  obtain ⟨ma,eq⟩ := Finset.mem_filter.mp ha
  obtain ⟨mb,no⟩ := Finset.mem_sdiff.mp hb
  exact no (Finset.mem_filter.mpr ⟨mb,((same b mb i ib).trans (same a ma i ia).symm).trans eq⟩)

private theorem no_extra (tri : S.Triangles) (dis : S.Distinct)
    {L R : Finset (Fin S.f)} (cl : S.dualConnected L) (cr : S.dualConnected R)
    (ex : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R)))
    (ne : (S.usedEdges L ∩ S.usedEdges R).Nonempty) :
    S.usedVertices L ∩ S.usedVertices R ⊆
      (S.usedEdges L ∩ S.usedEdges R).biUnion (fun i => {S.left i,S.right i}) := by
  intro v hv
  by_contra missing
  have off (i) (hi : i ∈ S.usedEdges L ∩ S.usedEdges R) :
      atom v (S.left i) = 0 ∧ atom v (S.right i) = 0 := by
    have a : S.left i ≠ v := fun h => missing (Finset.mem_biUnion.mpr ⟨i,hi,by simp [h]⟩)
    have b : S.right i ≠ v := fun h => missing (Finset.mem_biUnion.mpr ⟨i,hi,by simp [h]⟩)
    simp [atom,Pi.basisFun_apply,a,b]
  have zero := LinearMap.mem_ker.mp (S.complex tri ⟨atom v,rfl⟩)
  obtain ⟨z,l,r⟩ := S.glue_labels dis ex (x := S.d₀ (atom v)) (y := 0)
    (fun t _ => congrFun zero t) (fun t _ => by rw [map_zero]; rfl) (fun i hi => by
      change atom v (S.left i) + atom v (S.right i) = 0
      rw [(off i hi).1,(off i hi).2,zero_add])
  obtain ⟨i,hi⟩ := ne
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
  obtain ⟨vl,vr⟩ := Finset.mem_inter.mp hv
  have le := S.constant_on tri cl (z - atom v)
    (fun j m => by rw [map_sub,Pi.sub_apply,l j m,sub_self]) vl
    (show S.left i ∈ S.usedVertices L from Finset.mem_biUnion.mpr ⟨i,a,by simp⟩)
  have ri := S.constant_on tri cr z r vr
    (show S.left i ∈ S.usedVertices R from Finset.mem_biUnion.mpr ⟨i,b,by simp⟩)
  rw [Pi.sub_apply,Pi.sub_apply,(off i hi).1,sub_zero,← ri] at le
  simp [atom,Pi.basisFun_apply] at le

theorem piece_induct (nerve : S.Nerve U) (tri : S.Triangles) (distinct : S.Distinct)
    (split : ∀ {B}, S.dualConnected B → S.free B → 1 < B.card →
      ∃ L R, L ∪ R = B ∧ Disjoint L R ∧ S.dualConnected L ∧ S.dualConnected R ∧
        ∃ t ∈ B, (S.usedEdges L ∩ S.usedEdges R).Nonempty ∧
          (S.usedEdges L ∩ S.usedEdges R) ⊆ S.sidesOf t ∧
          (S.usedEdges L ∩ S.usedEdges R).card ≤ 2)
    (good : Finset (Fin S.f) → Prop)
    (single : ∀ t, good {t})
    (glue : ∀ L R, Disjoint L R → S.thin (L ∪ R) →
      (∃ t ∈ L ∪ R, (S.usedEdges L ∩ S.usedEdges R).Nonempty ∧
        (S.usedEdges L ∩ S.usedEdges R) ⊆ S.sidesOf t ∧
        (S.usedEdges L ∩ S.usedEdges R).card ≤ 2) →
      S.usedVertices L ∩ S.usedVertices R =
        (S.usedEdges L ∩ S.usedEdges R).biUnion (fun i => {S.left i,S.right i}) →
      good L → good R → good (L ∪ R))
    {A : Finset (Fin S.f)} (con : S.dualConnected A) (fr : S.free A)
    (thin : S.thin A) (ex : S.ExactOn A (S.usedEdges A)) : good A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases large : 1 < A.card
    · obtain ⟨L,R,rfl,dis,cl,cr,meet⟩ := split con fr large
      obtain ⟨t,ht,ne,sub,few⟩ := meet
      obtain ⟨i,hi⟩ := ne
      obtain ⟨fl,fr⟩ := S.shared_once dis thin hi
      have tl : S.thin L := fun i =>
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans (thin i)
      have tr : S.thin R := fun i =>
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans (thin i)
      have shared : (S.usedEdges L ∩ S.usedEdges R).biUnion (fun i => {S.left i,S.right i})
          ⊆ S.usedVertices L ∩ S.usedVertices R := by
        intro v hv
        obtain ⟨i,hi,p⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,a,p⟩,Finset.mem_biUnion.mpr ⟨i,b,p⟩⟩
      have left : L ⊂ L ∪ R := by
        obtain ⟨a,ha⟩ := cr.1
        exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
          ⟨a,Finset.mem_union_right _ ha,Finset.disjoint_left.mp dis.symm ha⟩
      have right : R ⊂ L ∪ R := by
        obtain ⟨a,ha⟩ := cl.1
        exact (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
          ⟨a,Finset.mem_union_left _ ha,Finset.disjoint_left.mp dis ha⟩
      have rev : S.ExactOn (R ∪ L) (S.usedEdges (R ∪ L)) := by rw [Finset.union_comm]; exact ex
      exact glue L R dis thin ⟨t,ht,⟨i,hi⟩,sub,few⟩
        (Finset.Subset.antisymm (S.no_extra tri distinct cl cr ex ⟨i,hi⟩) shared)
        (ih L left cl ⟨i,fl⟩ tl (S.cut_exact nerve tri distinct ex few))
        (ih R right cr ⟨i,fr⟩ tr (S.cut_exact nerve tri distinct rev (by rw [Finset.inter_comm]; exact few)))
    have pos := con.1.card_pos
    obtain ⟨t,eq⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    rw [eq]
    exact single t

end
end WeakSakuma.Terminal.Skeleton
end
