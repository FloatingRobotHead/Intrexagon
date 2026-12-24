module

public import Intrexagon.Fit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}

def LocalSide (U : Set X) (x : X) := ∀ W ∈ 𝓝 x, ∃ D ⊆ W ∩ U,
  IsPreconnected D ∧ D ∈ 𝓝[U] x

structure Bank (S U : Set X) : Prop where
  opened : IsOpen U
  connected : IsPreconnected U
  edge : closure U = U ∪ S
  near : ∀ x ∈ S, LocalSide U x

structure Split (S U V : Set X) : Prop where
  left : Bank S U
  right : Bank S V
  sep : Disjoint U V
  cover : Sᶜ = U ∪ V

theorem Bank.limit (h : Bank S U) : S ⊆ closure U :=
  subset_union_right.trans h.edge.symm.subset

theorem Bank.meet (h : Bank S U) (a : x ∈ S) (m : V ∈ 𝓝 x) : (V ∩ U).Nonempty :=
  mem_closure_iff_nhds.mp (h.limit a) _ m

theorem Split.swap (h : Split S U V) : Split S V U :=
  ⟨h.right,h.left,h.sep.symm,h.cover.trans (union_comm _ _)⟩

theorem Split.closed (h : Split S U V) : IsClosed S :=
  isOpen_compl_iff.mp (h.cover.symm ▸ h.left.opened.union h.right.opened)

theorem Split.miss (h : Split S U V) : Disjoint U S :=
  disjoint_left.mpr fun _ i => h.cover.symm.subset (Or.inl i)

theorem Split.out (h : Split S U V) (m : x ∉ S) : x ∈ U ∨ x ∈ V := h.cover.subset m

theorem Split.opposite (h : Split S U V) : closure U = Vᶜ := by
  rw [h.left.edge]
  refine Subset.antisymm ?_ ?_
  · rintro z (a|a)
    · exact disjoint_left.mp h.sep a
    exact disjoint_right.mp h.swap.miss a
  intro z m
  by_cases n : z ∈ S
  · exact Or.inr n
  exact Or.inl ((h.out n).resolve_right m)

theorem Split.inter (h : Split S U V) : closure U ∩ closure V = S := by
  rw [h.left.edge,h.right.edge,← inter_union_distrib_right,disjoint_iff_inter_eq_empty.mp h.sep,empty_union]

theorem Split.full (h : Split S U V) : closure U ∪ closure V = univ := by
  rw [h.opposite,h.right.edge,union_comm V,← union_assoc,union_right_comm,compl_union_self,univ_union]

theorem Split.either (h : Split S U V) (c : IsPreconnected D) (m : Disjoint D S) :
    D ⊆ U ∨ D ⊆ V :=
  c.subset_or_subset h.left.opened h.right.opened h.sep
    (fun _ t => h.out (disjoint_left.mp m t))

theorem Split.fills (h : Split S U V) (c : IsPreconnected D) (m : Disjoint D S)
    (t : (D ∩ U).Nonempty) : D ⊆ U := by
  obtain ⟨x,i,j⟩ := t
  exact (h.either c m).resolve_right (fun s => disjoint_left.mp h.sep j (s i))

theorem Split.rev (h : Split S I O) (q : Split T U V) (u : O ⊆ V) : U ⊆ I := by
  intro z m
  have t : z ∉ closure O := by
    intro a
    exact (q.swap.opposite.subset (closure_mono u a)) m
  rw [h.swap.opposite] at t
  exact not_not.mp t

theorem Split.clean (h : Split S I O) (q : Split T U V) (u : O ⊆ V)
    (m : x ∈ S) (n : x ∉ T) : x ∈ V :=
  (q.swap.out n).resolve_right (fun i => disjoint_left.mp h.miss (h.rev q u i) m)

theorem Split.germ (h : Split S I O) (q : Split T U V) (u : O ⊆ V)
    (m : x ∈ S) (n : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ T) : ∀ᶠ y in 𝓝 x, y ∈ I → y ∈ U := by
  obtain ⟨D,l,c,r⟩ := h.left.near x m {y | y ∈ S ↔ y ∈ T} n
  have w : Disjoint D T := disjoint_left.mpr fun _ t a =>
    disjoint_left.mp h.miss (l t).2 ((l t).1.mpr a)
  obtain ⟨E,g,s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp r
  obtain ⟨y,i,j⟩ := q.left.meet (n.self_of_nhds.mp m) g
  have f := q.fills c w ⟨y,s ⟨i,h.rev q u j⟩,j⟩
  filter_upwards [g] with y t a
  exact f (s ⟨t,a⟩)

theorem Split.less (h : Split S U V) (m : D ⊆ S) (n : (S \ D).Nonempty) :
    IsPreconnected Dᶜ := by
  obtain ⟨z,i,j⟩ := n
  have a : IsPreconnected (U ∪ (S \ D)) :=
    h.left.connected.subset_closure subset_union_left
      (union_subset subset_closure (sdiff_subset.trans h.left.limit))
  have b : IsPreconnected (V ∪ (S \ D)) :=
    h.right.connected.subset_closure subset_union_left
      (union_subset subset_closure (sdiff_subset.trans h.right.limit))
  have e : Dᶜ = (U ∪ (S \ D)) ∪ (V ∪ (S \ D)) := by
    ext x
    have := @m x
    have hc : x ∈ Sᶜ ↔ x ∈ U ∪ V := by rw [h.cover]
    simp only [mem_union,mem_compl_iff,Set.mem_sdiff] at hc ⊢
    tauto
  rw [e]
  exact a.union z (Or.inr ⟨i,j⟩) (Or.inr ⟨i,j⟩) b

end
end Tame.Banks

end
