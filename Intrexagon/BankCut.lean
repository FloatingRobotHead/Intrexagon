module

public import Intrexagon.Banks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}

structure Cut (A B D I O U P V Q : Set X) : Prop where
  first : IsClosed A
  last : IsClosed B
  disk : IsClosed D
  ab : A ∩ D = A ∩ B
  ba : B ∩ D = B ∩ A
  old : Split (A ∪ B) I O
  left : Split (A ∪ D) U P
  right : Split (B ∪ D) V Q
  guard : O ⊆ P
  guard' : O ⊆ Q
  x : (A \ B).Nonempty
  y : (B \ A).Nonempty

namespace Cut
variable (h : Cut A B D I O U P V Q)
include h

theorem swap : Cut B A D I O V Q U P :=
  ⟨h.last,h.first,h.disk,h.ba,h.ab,by rw [union_comm]; exact h.old,h.right,h.left,h.guard',h.guard,h.y,h.x⟩

theorem sub : U ⊆ I := h.old.rev h.left h.guard

theorem outside (m : x ∈ A) (n : x ∉ B) : x ∈ Q :=
  h.old.clean h.right h.guard' (Or.inl m)
    (fun r => n (r.elim id fun k => (h.ab.subset ⟨m,k⟩).2))

theorem inner : U ⊆ Q := by
  have f : Disjoint U (B ∪ D) := disjoint_union_right.mpr
    ⟨h.old.miss.mono h.sub subset_union_right,h.left.miss.mono_right subset_union_right⟩
  obtain ⟨x,i,j⟩ := h.x
  obtain ⟨y,q,u⟩ := h.left.left.meet (Or.inl i) (h.right.right.opened.mem_nhds (h.outside i j))
  exact h.right.swap.fills h.left.left.connected f ⟨y,u,q⟩

theorem apart : Disjoint U (closure V) :=
  disjoint_left.mpr fun _ j m => (h.right.opposite.subset m) (h.inner j)

theorem meet : closure U ∩ closure V = D := by
  have q : A ∩ (B ∪ D) ⊆ D := by
    rw [inter_union_distrib_left,h.ab]
    exact union_subset (h.ab.symm.subset.trans inter_subset_right)
      (h.ab.symm.subset.trans inter_subset_right)
  refine Subset.antisymm ?_ (subset_inter (subset_union_right.trans h.left.left.limit)
    (subset_union_right.trans h.right.left.limit))
  rintro z ⟨m,n⟩
  have a := (h.left.left.edge.subset m).resolve_left (disjoint_right.mp h.apart n)
  have b := (h.right.left.edge.subset n).resolve_left (disjoint_right.mp h.swap.apart m)
  exact a.elim (fun x => q ⟨x,b⟩) id

theorem fence (i : x ∈ A) (n : x ∉ B) : x ∉ closure (I ∩ P) := by
  have z : x ∉ D := fun m => n (h.ab.subset ⟨i,m⟩).2
  have t : ∀ᶠ y in 𝓝 x, y ∈ A ∪ B ↔ y ∈ A ∪ D := by
    filter_upwards [h.last.isOpen_compl.mem_nhds n,h.disk.isOpen_compl.mem_nhds z] with y k m
    exact (or_iff_left k).trans (or_iff_left m).symm
  have g := h.old.germ h.left h.guard (Or.inl i) t
  intro e
  obtain ⟨y,f,r,s⟩ := mem_closure_iff_nhds.mp e _ g
  exact disjoint_left.mp h.left.sep (f r) s

theorem residual : I ∩ P ∩ Q = ∅ := by
  let W := I ∩ P ∩ Q
  have o : IsOpen W := (h.old.left.opened.inter h.left.right.opened).inter h.right.right.opened
  have c : IsPreconnected (A ∩ B)ᶜ :=
    h.old.less (inter_subset_left.trans subset_union_left) (by
      obtain ⟨x,m,n⟩ := h.x
      exact ⟨x,Or.inl m,fun k => n k.2⟩)
  have z : closure W ∩ (A ∩ B)ᶜ ⊆ W := by
    rintro x ⟨m,n⟩
    have i : x ∉ A := fun r => h.fence r (fun t => n ⟨r,t⟩) (closure_mono inter_subset_left m)
    have j : x ∉ B := fun r => h.swap.fence r (fun t => n ⟨t,r⟩)
      (closure_mono (show W ⊆ I ∩ Q from fun _ e => ⟨e.1.1,e.2⟩) m)
    have l : x ∉ D := by
      intro k
      have t : ∀ᶠ y in 𝓝 x, y ∈ A ∪ D ↔ y ∈ B ∪ D := by
        filter_upwards [h.first.isOpen_compl.mem_nhds i,h.last.isOpen_compl.mem_nhds j] with y a b
        exact (or_iff_right a).trans (or_iff_right b).symm
      have g := h.left.swap.germ h.right h.inner (Or.inr k) t
      obtain ⟨y,f,⟨_,p⟩,q⟩ := mem_closure_iff_nhds.mp m _ g
      exact disjoint_left.mp h.right.sep (f p) q
    have s := (h.old.left.edge.subset (closure_mono
      (inter_subset_left.trans inter_subset_left) m)).resolve_right (not_or.mpr ⟨i,j⟩)
    exact ⟨⟨s,(h.left.right.edge.subset (closure_mono
      (inter_subset_left.trans inter_subset_right) m)).resolve_right (not_or.mpr ⟨i,l⟩)⟩,
      (h.right.right.edge.subset (closure_mono inter_subset_right m)).resolve_right
        (not_or.mpr ⟨j,l⟩)⟩
  by_contra n
  obtain ⟨x,i⟩ := Set.nonempty_iff_ne_empty.mpr n
  have f := Poly.fills c (U := W)
    ⟨x,fun k => disjoint_left.mp h.old.miss i.1.1 (Or.inl k.1),i⟩ z
    (fun _ m => mem_nhdsWithin_of_mem_nhds (o.mem_nhds m.2))
  obtain ⟨y,j,k⟩ := h.x
  exact disjoint_left.mp h.old.miss (f (show y ∉ A ∩ B from fun l => k l.2)).1.1 (Or.inl j)

theorem cover : closure U ∪ closure V = closure I := by
  refine Subset.antisymm (union_subset (closure_mono h.sub) (closure_mono h.swap.sub)) ?_
  intro z m
  by_cases a : z ∈ closure U
  · exact Or.inl a
  by_cases b : z ∈ closure V
  · exact Or.inr b
  have p : z ∈ P := not_not.mp (fun n => a (h.left.opposite.symm.subset n))
  have q : z ∈ Q := not_not.mp (fun n => b (h.right.opposite.symm.subset n))
  rcases h.old.left.edge.subset m with i|i
  · exact (notMem_empty z (h.residual.subset ⟨⟨i,p⟩,q⟩)).elim
  exact i.imp (fun t => h.left.left.limit (Or.inl t)) (fun t => h.right.left.limit (Or.inl t))

end Cut

end
end Tame.Banks

end
