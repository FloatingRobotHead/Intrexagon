module

public import Intrexagon.BankOrient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Banks
open Set Function Topology Filter Metric Sides
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S U V A B W : Set X} {x : X} {f : X → ℝ}

theorem LocalSide.near_eq (p : LocalSide U x) (t : ∀ᶠ y in 𝓝 x, y ∈ V ↔ y ∈ U) :
    LocalSide V x := by
  intro D m
  obtain ⟨B,g,c,h⟩ := p _ (inter_mem m t)
  obtain ⟨L,i,k⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  refine ⟨B,fun _ b => ⟨(g b).1.1,(g b).1.2.mpr (g b).2⟩,c,
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_,inter_mem i t,?_⟩⟩
  exact fun _ w => k ⟨w.1.1,w.1.2.mp w.2⟩

theorem Split.compactify [T2Space Y] [PreconnectedSpace Y] {j : X → Y}
    (p : Split S U V) (o : IsOpenEmbedding j) (c : IsCompact (closure U))
    (s : IsConnected S) : Split (j '' S) (j '' U) (j '' closure U)ᶜ := by
  let R := (j '' closure U)ᶜ
  have r : IsOpen R := (c.image o.continuous).isClosed.isOpen_compl
  have e : closure (j '' U) = j '' closure U := Subset.antisymm
    (closure_minimal (image_mono subset_closure) (c.image o.continuous).isClosed)
    (o.continuous.continuousOn.image_closure)
  have w : j '' V ⊆ R := by
    intro y h k
    obtain ⟨x,l,rfl⟩ := h
    exact p.opposite.subset (o.injective.mem_set_image.mp k) l
  have q : Bank (j '' S) (j '' U) := by
    refine ⟨o.isOpenMap _ p.left.opened,p.left.connected.image _ o.continuous.continuousOn,
      by rw [e,p.left.edge,image_union],?_⟩
    rintro _ ⟨x,i,rfl⟩
    exact (p.left.near x i).image o
  have d : Disjoint (j '' U) R :=
    disjoint_left.mpr fun _ h n => n (image_mono subset_closure h)
  have g : Disjoint R (j '' S) :=
    disjoint_left.mpr fun _ h n => h (image_mono p.left.limit n)
  have b : (j '' S)ᶜ = j '' U ∪ R := by
    refine Subset.antisymm ?_ (union_subset
      (disjoint_image_of_injective o.injective p.miss).subset_compl_right g.subset_compl_right)
    intro y i
    by_cases n : y ∈ j '' closure U
    · rw [p.left.edge,image_union] at n
      exact Or.inl (n.resolve_right i)
    exact Or.inr n
  have a : closure R = R ∪ j '' S := by
    refine Subset.antisymm ?_ (union_subset subset_closure ?_)
    · intro y i
      refine or_iff_not_imp_right.mpr fun n => (b.subset n).resolve_left ?_
      intro v
      obtain ⟨_,u,t⟩ := mem_closure_iff_nhds.mp i _ (q.opened.mem_nhds v)
      exact disjoint_left.mp d u t
    exact (image_mono p.right.limit).trans (o.continuous.continuousOn.image_closure.trans (closure_mono w))
  have l : ∀ x ∈ j '' S, LocalSide R x := by
    rintro _ ⟨x,h,rfl⟩
    apply ((p.right.near _ h).image o).near_eq
    filter_upwards [o.isOpen_range.mem_nhds (mem_range_self x)] with y m
    obtain ⟨x,rfl⟩ := m
    unfold R
    rw [mem_compl_iff,o.injective.mem_set_image,o.injective.mem_set_image,p.opposite]
    simp
  exact ⟨q,⟨r,connected_of_near (s.image _ o.continuous.continuousOn) r a g l,a,l⟩,d,b⟩

end
end Tame.Banks

end
