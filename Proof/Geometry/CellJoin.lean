module
public import CellParity
public import CellIntersection

@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function
open scoped Classical
noncomputable section

variable {V X : Type} {U : V → Set X} (S : Numbered U)

private abbrev incident (v : V) (A : Finset (Fin S.sk.e)) :=
  A.filter fun i => v ∈ (S.E i).val

private theorem incident_pos (v : V) (A : Finset (Fin S.sk.e)) :
    0 < (S.incident v A).card ↔ {v} ∈ S.lines A := by
  simp [incident,Finset.card_pos,Finset.Nonempty,lines]

private theorem degree_join {A B J C : Finset (Fin S.sk.e)}
    (inter : A ∩ B = J) (eq : C = (A ∪ B) \ J) (v : V)
    (ra : (S.incident v A).card ≤ 2) (rb : (S.incident v B).card ≤ 2)
    (ea : Even (S.incident v A).card) (eb : Even (S.incident v B).card)
    (meet : 0 < (S.incident v A).card → 0 < (S.incident v B).card →
      0 < (S.incident v J).card) :
    (S.incident v C).card ≤ 2 ∧ (0 < (S.incident v J).card →
      (0 < (S.incident v C).card ↔ (S.incident v J).card = 1)) := by
  have ij : S.incident v A ∩ S.incident v B = S.incident v J := by
    simp only [incident,← inter,Finset.filter_inter_distrib]
  have cj : S.incident v C = (S.incident v A ∪ S.incident v B) \ S.incident v J := by
    rw [eq]
    ext i
    simp only [incident,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    tauto
  have a : S.incident v J ⊆ S.incident v A := ij ▸ Finset.inter_subset_left
  have b : S.incident v J ⊆ S.incident v B := ij ▸ Finset.inter_subset_right
  have la := Finset.card_le_card a
  have lb := Finset.card_le_card b
  have sum := Finset.card_union_add_card_inter (S.incident v A) (S.incident v B)
  rw [ij] at sum
  have diff := Finset.card_sdiff_add_card_eq_card (a.trans
    (Finset.subset_union_left (s₂ := S.incident v B)))
  rw [← cj] at diff
  rw [Nat.even_iff] at ea eb
  omega

private theorem common_line_point {i j : Fin S.sk.e} (diff : i ≠ j)
    {s : Set V} (ne : s.Nonempty) (hi : s ⊆ (↑(S.E i).val : Set V))
    (hj : s ⊆ (↑(S.E j).val : Set V)) : ∃ v, s = {v} := by
  obtain ⟨v,hv⟩ := ne
  refine ⟨v,Set.eq_singleton_iff_unique_mem.mpr ⟨hv,?_⟩⟩
  intro w hw
  by_contra d
  have same (k : Fin S.sk.e) (hk : s ⊆ (↑(S.E k).val : Set V)) :
      ({w,v} : Finset V) = (S.E k).val :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨hk hw,Finset.singleton_subset_iff.mpr (hk hv)⟩)
      (by rw [Finset.card_pair d,(S.E k).property.1])
  exact diff (S.E.injective (Subtype.ext ((same i hi).symm.trans (same j hj))))

private theorem lines_join {A B J C : Finset (Fin S.sk.e)}
    (eq : C = (A ∪ B) \ J)
    (deg : ∀ v : V, 0 < (S.incident v J).card →
      (0 < (S.incident v C).card ↔ (S.incident v J).card = 1)) :
    S.lines C = (S.lines A ∪ S.lines B) \ (S.lines J \ S.tips J) := by
  ext s
  constructor
  · rintro ⟨ne,i,hi,h⟩
    have m := hi
    rw [eq,Finset.mem_sdiff,Finset.mem_union] at m
    refine ⟨m.1.imp (fun a => ⟨ne,i,a,h⟩) (fun b => ⟨ne,i,b,h⟩),?_⟩
    rintro ⟨⟨_,j,hj,g⟩,out⟩
    have d : i ≠ j := fun e => m.2 (e.symm ▸ hj)
    obtain ⟨v,rfl⟩ := S.common_line_point d ne h g
    have p := (S.incident_pos v J).mpr ⟨ne,j,hj,g⟩
    exact out ⟨v,rfl,(deg v p).mp ((S.incident_pos v C).mpr ⟨ne,i,hi,h⟩)⟩
  rintro ⟨ab,avoid⟩
  have inc : s ∈ S.lines (A ∪ B) := by
    rcases ab with ⟨ne,i,hi,h⟩|⟨ne,i,hi,h⟩
    · exact ⟨ne,i,Finset.mem_union_left _ hi,h⟩
    exact ⟨ne,i,Finset.mem_union_right _ hi,h⟩
  obtain ⟨ne,i,hi,h⟩ := inc
  by_cases m : i ∈ J
  · have tip : s ∈ S.tips J := by_contra fun n => avoid ⟨⟨ne,i,m,h⟩,n⟩
    obtain ⟨v,rfl,p⟩ := tip
    have pos : 0 < (S.incident v J).card := p.symm ▸ (by decide : 0 < (1:ℕ))
    exact (S.incident_pos v C).mp ((deg v pos).mpr p)
  exact ⟨ne,i,by rw [eq]; exact Finset.mem_sdiff.mpr ⟨hi,m⟩,h⟩

theorem cell_join {L R : Finset (Fin S.sk.f)} (dis : Disjoint L R)
    (thin : S.sk.thin (L ∪ R))
    (verts : S.sk.usedVertices L ∩ S.sk.usedVertices R =
      (S.sk.usedEdges L ∩ S.sk.usedEdges R).biUnion (fun i => {S.sk.left i,S.sk.right i}))
    (regL : S.regular L) (regR : S.regular R) :
    let J := S.sk.usedEdges L ∩ S.sk.usedEdges R
    S.regular (L ∪ R) ∧ S.lines J ⊆ S.border L ∩ S.border R ∧
      S.border (L ∪ R) = (S.border L ∪ S.border R) \ (S.lines J \ S.tips J) := by
  let J := S.sk.usedEdges L ∩ S.sk.usedEdges R
  obtain ⟨common,eq⟩ := S.border_union dis thin
  have used (A) (v : V) (p : 0 < (S.incident v (S.sk.faceBoundary A)).card) :
      {v} ∈ S.cells A := by
    obtain ⟨ne,i,h,m⟩ := (S.incident_pos v _).mp p
    exact S.used_edge_cell (S.boundary_used _ h) ne m
  have meet (v : V) (a : 0 < (S.incident v (S.sk.faceBoundary L)).card)
      (b : 0 < (S.incident v (S.sk.faceBoundary R)).card) : 0 < (S.incident v J).card := by
    rw [S.incident_pos,show S.lines J = _ from (S.cells_inter dis verts).symm]
    exact ⟨used L v a,used R v b⟩
  have proof (v : V) := S.degree_join common eq v (regL v) (regR v)
    (S.degree_even L v) (S.degree_even R v) (meet v)
  refine ⟨fun v => (proof v).1,?_,S.lines_join eq (fun v => (proof v).2)⟩
  rintro s ⟨ne,i,hi,h⟩
  obtain ⟨a,b⟩ := Finset.mem_inter.mp (common.symm ▸ hi)
  exact ⟨⟨ne,i,a,h⟩,⟨ne,i,b,h⟩⟩

end
end WeakSakuma.Terminal.Numbered
end
