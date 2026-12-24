module

public import Intrexagon.EdgeDegree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K M : Set R3} {x y z v a b p : R3}

structure Rings (K : Set R3) (C : Set (Set R3)) : Prop where
  finite : C.Finite
  loops : ∀ L ∈ C, Loop L
  sep : ∀ L ∈ C, ∀ B ∈ C, L ≠ B → Disjoint L B
  union : K = ⋃₀ C

theorem Marked.rings (p : Marked K M) : ∃ C, Rings K C := by

  let D := {d : R3 × R3 | Clear K M d.1 d.2}
  have fin : D.Finite := (p.finite.prod p.finite).subset fun d h => ⟨h.left,h.right⟩
  letI : Finite D := fin.to_subtype
  let a (d : D) := d.val.1
  let b (d : D) := d.val.2
  let r (d : D) : D := ⟨d.val.swap,d.property.symm⟩
  choose z next diff unique using fun i : D => p.partner i.property
  let s (d : D) : D := ⟨(a d,z d),next d⟩
  have sn (d) : s d ≠ d := fun e => diff d (congrArg b e)
  have only (i j : D) (eq : a i = a j) : i = j ∨ i = s j := by
    have h : Clear K M (a j) (b i) := eq ▸ (show Clear K M (a i) (b i) from i.property)
    exact (unique j _ h).imp (fun e => Subtype.ext (Prod.ext eq e))
      (fun e => Subtype.ext (Prod.ext eq e))
  have inv : Involutive s := fun d => (only (s (s d)) d rfl).resolve_right (sn _)
  obtain ⟨P,L,inst,γ,pick,_,_,_,g,hulls,sep,im⟩ :=
    SegmentCycle.realize r s (fun _ => rfl) inv
      (fun d e => d.property.ne (congrArg b e)) sn a b (fun _ => rfl) only
      (fun i => i.property.ne) (fun i j n m x u v => Clear.meet p.wire i.property j.property
        u v (fun e => n (Subtype.ext e)) (fun e => m (Subtype.ext e)))
  let B (i) := range (γ i)
  refine ⟨range B,finite_range B,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,(g i).continuous.isClosedEmbedding (g i).injective,rfl⟩,(hulls i).hulls⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ n
    exact sep i j (fun h => n (congrArg B h))
  rw [sUnion_range,← im]
  refine Subset.antisymm ?_ (iUnion₂_subset fun i _ => i.property.sub)
  intro y m
  obtain ⟨v,w,t,i⟩ := p.clear m
  rcases pick ⟨(v,w),t⟩ with h|h
  · exact mem_iUnion₂.mpr ⟨_,h,i⟩
  exact mem_iUnion₂.mpr ⟨_,h,rev i⟩

theorem crossing {S D : Set R3} (p : Round S) (q : Round D) (t : Cross S D) :
    ∃ C, Rings (S ∩ D) C := by
  obtain ⟨M,m⟩ := (wire t).marked (p.compact.inter_right q.compact.isClosed)
  exact m.rings

variable {C : Set (Set R3)} {L : Set R3}

theorem Rings.sub (h : Rings K C) (m : L ∈ C) : L ⊆ K := by
  rw [h.union]
  exact subset_sUnion_of_mem m

theorem loop_closed (h : Loop L) : IsClosed L := by
  obtain ⟨⟨a,t,rfl⟩,_⟩ := h
  exact t.isClosed_range

theorem loop_nonempty (h : Loop L) : L.Nonempty := by
  obtain ⟨⟨a,t,rfl⟩,_⟩ := h
  exact range_nonempty _

theorem loop_connected (h : Loop L) : IsPreconnected L := by
  obtain ⟨⟨a,t,rfl⟩,_⟩ := h
  exact isPreconnected_range t.continuous

end
end Tame.Edges

end
