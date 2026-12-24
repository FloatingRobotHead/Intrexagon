module
public import PieceCells

@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem face_pair {t : Fin S.sk.f} {a b : V} (ab : a ≠ b)
    (ha : a ∈ (S.T t).val) (hb : b ∈ (S.T t).val) :
    ∃ i, (S.E i).val = {a,b} := by
  obtain ⟨x,hx⟩ := (S.T t).property.2
  have h : ({a,b} : Finset V) ⊆ (S.T t).val := by simp [Finset.insert_subset_iff,ha,hb]
  exact ⟨S.E.symm ⟨{a,b},Finset.card_pair ab,x,fun i hi => hx i (h hi)⟩,
    by rw [Equiv.apply_symm_apply]⟩

theorem face_vertex_used {A : Finset (Fin S.sk.f)} {t : Fin S.sk.f}
    (ht : t ∈ A) {v : V} (hv : v ∈ (S.T t).val) :
    S.v.symm v ∈ S.sk.usedVertices A := by
  obtain ⟨w,hw,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset V).card < (S.T t).val.card by rw [Finset.card_singleton,(S.T t).property.1]; decide)
  obtain ⟨i,eq⟩ := S.face_pair (Finset.notMem_singleton.mp ne) hw hv
  have mem : i ∈ S.sk.usedEdges A :=
    Finset.mem_biUnion.mpr ⟨t,ht,(S.sides i t).mpr (by simp [eq,Finset.insert_subset_iff,hw,hv])⟩
  have vert : v ∈ (S.E i).val := by simp [eq]
  refine Finset.mem_biUnion.mpr ⟨i,mem,?_⟩
  simpa only [Finset.mem_insert,Finset.mem_singleton,Equiv.symm_apply_eq] using
    (S.ends i v).mp vert

theorem used_edge_cell {A : Finset (Fin S.sk.f)} {i : Fin S.sk.e}
    (hi : i ∈ S.sk.usedEdges A) {s : Set V} (ne : s.Nonempty)
    (sub : s ⊆ (↑(S.E i).val : Set V)) : s ∈ S.cells A := by
  obtain ⟨t,ht,side⟩ := Finset.mem_biUnion.mp hi
  exact ⟨ne,t,ht,fun _ h => (S.sides i t).mp side (sub h)⟩

theorem cells_inter {L R : Finset (Fin S.sk.f)} (dis : Disjoint L R)
    (verts : S.sk.usedVertices L ∩ S.sk.usedVertices R =
      (S.sk.usedEdges L ∩ S.sk.usedEdges R).biUnion (fun e => {S.sk.left e,S.sk.right e})) :
    S.cells L ∩ S.cells R = S.lines (S.sk.usedEdges L ∩ S.sk.usedEdges R) := by
  ext s
  constructor
  · rintro ⟨⟨ne,t,ht,st⟩,_,u,hu,su⟩
    refine ⟨ne,?_⟩
    obtain ⟨v,hv⟩ := ne
    by_cases single : ∀ j ∈ s, j = v
    case neg =>
      push Not at single
      obtain ⟨w,hw,n⟩ := single
      obtain ⟨i,e⟩ := S.face_pair n (st hw) (st hv)
      have inc (k) (h : s ⊆ (↑(S.T k).val : Set V)) : (S.E i).val ⊆ (S.T k).val := by
        rw [e]
        exact Finset.insert_subset_iff.mpr ⟨h hw,Finset.singleton_subset_iff.mpr (h hv)⟩
      refine ⟨i,Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨t,ht,(S.sides i t).mpr (inc _ st)⟩,
         Finset.mem_biUnion.mpr ⟨u,hu,(S.sides i u).mpr (inc _ su)⟩⟩,?_⟩
      intro z hz
      by_contra m
      have labels (k) (h : s ⊆ (↑(S.T k).val : Set V)) :
          insert z (S.E i).val = (S.T k).val :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨h hz,inc _ h⟩)
          (by rw [Finset.card_insert_of_notMem m,(S.E i).property.1,(S.T k).property.1])
      have eq := S.T.injective (Subtype.ext ((labels _ st).symm.trans (labels _ su)))
      exact Finset.disjoint_left.mp dis ht (eq.symm ▸ hu)
    have both : S.v.symm v ∈ S.sk.usedVertices L ∩ S.sk.usedVertices R :=
      Finset.mem_inter.mpr ⟨S.face_vertex_used ht (st hv),S.face_vertex_used hu (su hv)⟩
    rw [verts] at both
    obtain ⟨i,common,endpoint⟩ := Finset.mem_biUnion.mp both
    have contains : v ∈ (S.E i).val := by
      apply (S.ends i v).mpr
      simpa only [Finset.mem_insert,Finset.mem_singleton,Equiv.symm_apply_eq] using endpoint
    exact ⟨i,common,fun j hj => single j hj ▸ contains⟩
  rintro ⟨ne,i,h,sub⟩
  obtain ⟨l,r⟩ := Finset.mem_inter.mp h
  exact ⟨S.used_edge_cell l ne sub,S.used_edge_cell r ne sub⟩

end
end WeakSakuma.Terminal.Numbered
end
