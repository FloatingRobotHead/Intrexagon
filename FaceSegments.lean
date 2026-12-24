module
public import IncidentFaces
public import FacetDegree
public import TriangleInterval
public import CompactSegment

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {B : Set (Coords V)}

def blocks (K : Tower.Complex V) (B : Set (Coords V)) : Set (Finset V × Finset V) :=
  {P | ∃ x ∈ B, P ∈ stations K x}

abbrev Pieces (K : Tower.Complex V) (B : Set (Coords V)) := ↥(blocks K B)

namespace CollisionData
variable (h : CollisionData K v W B)

theorem info (j : Pieces K B) (d : CollisionData K v W B) :
    admissible K W j.val.1 j.val.2 ∧ j.val.1.card = 3 ∧ j.val.2.card = 3 ∧
    (facePair K v j.val.1 j.val.2).Nonempty ∧ facePair K v j.val.1 j.val.2 ⊆ B := by
  obtain ⟨x,hx,p⟩ := j.property
  obtain ⟨ok,a,b⟩ := d.valid x hx _ p
  exact ⟨ok,p.1.1,p.2.1,⟨x,a⟩,b⟩

include h in
theorem station_iff (j : Pieces K B) (x : Coords V) (hx : x ∈ B) :
    j.val ∈ stations K x ↔ x ∈ facePair K v j.val.1 j.val.2 := by
  refine ⟨fun st => (h.valid x hx _ st).2.1,fun m => ?_⟩
  obtain ⟨ok,s,t,_⟩ := h.info j
  refine ⟨⟨s,?_,ok.1⟩,⟨t,?_,ok.2.1⟩⟩
  · intro i hi
    exact by_contra fun a => (coeffs_mem.mp hi) (m.1.2 _ a)
  · intro i hi
    exact by_contra fun a => (coeffs_mem.mp hi) (m.2.1.2 _ a)

include h in
theorem incident_count {x : Coords V} (hx : x ∈ B) :
    {j : Pieces K B | x ∈ facePair K v j.val.1 j.val.2}.ncard = (stations K x).ncard :=
  Set.ncard_congr (fun j _ => j.val)
    (fun j hj => (h.station_iff j x hx).mpr hj) (fun _ _ _ _ => Subtype.ext)
    (fun p hp => ⟨⟨p,x,hx,hp⟩,(h.valid x hx _ hp).2.1,rfl⟩)

theorem pieces_exist (d : CollisionData K v W B) :
    ∃ a b : Pieces K B → Coords V, ∀ j,
      facePair K v j.val.1 j.val.2 = segment ℝ (a j) (b j) := by
  have piece (j : Pieces K B) :
      ∃ x y, facePair K v j.val.1 j.val.2 = segment ℝ x y := by
    obtain ⟨ok,s,t,ne,_⟩ := d.info j
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < j.val.1.card by rw [s]; decide)
    let L : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact compact_segment ne (facePair_compact K v _ _) (facePair_convex v ok.1 ok.2.1)
      (L.comp (ContinuousLinearMap.fst ℝ _ _)) (fun _ hx _ hy eq => pair_eq d.generic ok s t hi hx hy eq)
  choose a b hab using piece
  exact ⟨a,b,hab⟩

end CollisionData

structure Decomposition (K : Tower.Complex V) (v : V → R3) (W : Set V) (B : Set (Coords V)) where
  data : CollisionData K v W B
  a : Pieces K B → Coords V
  b : Pieces K B → Coords V
  seg : ∀ j, facePair K v j.val.1 j.val.2 = segment ℝ (a j) (b j)

namespace Decomposition
variable (D : Decomposition K v W B)

theorem cover : B = ⋃ j, segment ℝ (D.a j) (D.b j) := by
  simp_rw [← D.seg]
  refine subset_antisymm ?_ (iUnion_subset fun j => (D.data.info j).2.2.2.2)
  intro x hx
  obtain ⟨p,hp⟩ := D.data.near x hx
  exact mem_iUnion.mpr ⟨⟨p,x,hx,hp⟩,(D.data.valid x hx p hp).2.1⟩

theorem ne (j) : D.a j ≠ D.b j := by
  obtain ⟨ok,s,t,_⟩ := D.data.info j
  exact fun e => pair_not_singleton D.data.generic ok s t ((D.seg j).trans (by rw [e]))

theorem meet (i j) (diff : i ≠ j) (x) (hi : x ∈ segment ℝ (D.a i) (D.b i))
    (hj : x ∈ segment ℝ (D.a j) (D.b j)) : x = D.a i ∨ x = D.b i := by
  rw [← D.seg] at hi hj
  obtain ⟨ok,s,t,_,sub⟩ := D.data.info i
  apply (pair_endpoints D.data.generic ok s t hi (D.seg i)).mpr
  by_contra h
  obtain ⟨a,b⟩ := pair_full_support hi h
  obtain ⟨p,q⟩ := (D.data.station_iff j _ (sub hi)).mpr hj
  apply diff
  apply Subtype.ext
  exact Prod.ext (Finset.eq_of_subset_of_card_le (a ▸ p.2.1) (p.1.trans s.symm).le)
    (Finset.eq_of_subset_of_card_le (b ▸ q.2.1) (q.1.trans t.symm).le)

theorem neighbor (i) (x : Coords V) (edge : x = D.a i ∨ x = D.b i) :
    ∃ j, j ≠ i ∧ (x = D.a j ∨ x = D.b j) ∧
      ∀ k, x = D.a k ∨ x = D.b k → k = i ∨ k = j := by
  have incl (j) (h : x = D.a j ∨ x = D.b j) : x ∈ segment ℝ (D.a j) (D.b j) :=
    h.elim (fun eq => eq.symm ▸ left_mem_segment ..) (fun eq => eq.symm ▸ right_mem_segment ..)
  have m := incl i edge
  rw [← D.seg] at m
  obtain ⟨ok,s,t,_,sub⟩ := D.data.info i
  have miss := (pair_endpoints D.data.generic ok s t m (D.seg i)).mp edge
  have count := D.data.count x (sub m) (pair_support_count D.data.generic ok s t m miss)
  let S := {j : Pieces K B | x ∈ facePair K v j.val.1 j.val.2}
  have n : S.ncard = 2 := (D.data.incident_count (sub m)).trans count
  have one : (S \ {i}).ncard = 1 := by rw [ncard_sdiff_singleton_of_mem (show i ∈ S from m),n]
  obtain ⟨j,eq⟩ := Set.ncard_eq_one.mp one
  have h : j ∈ S \ {i} := eq.symm ▸ mem_singleton _
  refine ⟨j,h.2,D.meet j i h.2 x ((D.seg j) ▸ h.1) (incl _ edge),fun k e => ?_⟩
  exact or_iff_not_imp_left.mpr fun ne =>
    (Set.ext_iff.mp eq k).mp ⟨show x ∈ facePair K v k.val.1 k.val.2 by rw [D.seg]; exact incl k e,ne⟩

end Decomposition
end
end WeakSakuma.Position
end
