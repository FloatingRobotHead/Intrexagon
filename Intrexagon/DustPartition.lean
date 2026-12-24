module

public import Intrexagon.BandStage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {X : Type} [MetricSpace X] {L : Set X}
  {ι : Type} {Y : Type} {U : Y → Set X}

theorem pieces (c : IsCompact L) (q : IsTotallyDisconnected L)
    (op : ∀ y, IsOpen (U y)) (cover : ∀ x ∈ L, ∃ y, x ∈ U y) :
    ∃ ι : Type, Finite ι ∧ ∃ (A : ι → Set X) (p : ι → Y),
      (∀ i, IsCompact (A i) ∧ (A i).Nonempty ∧ A i ⊆ L ∧ A i ⊆ U (p i)) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧ L ⊆ ⋃ i, A i := by
  let _ := isCompact_iff_compactSpace.mp c
  let _ := totallyDisconnectedSpace_subtype_iff.mpr q
  obtain ⟨p,h,fit⟩ := Continuation.clopen_choice (U := fun y => (Subtype.val : L → X) ⁻¹' U y)
    (fun x => by
      obtain ⟨y,hy⟩ := cover _ x.property
      exact ⟨y,exists_isClopen_mem_of_isOpen ((op y).preimage continuous_subtype_val) hy⟩)
  refine ⟨range p,h.range_finite.to_subtype,fun i => Subtype.val '' {x | p x = i.val},
    Subtype.val,?_,?_,?_⟩
  · rintro ⟨_,x,rfl⟩
    refine ⟨(h.isClopen_fiber _).isClosed.isCompact.image continuous_subtype_val,
      ⟨_,x,rfl,rfl⟩,image_subset_iff.mpr (fun z _ => z.property),image_subset_iff.mpr ?_⟩
    intro y e
    change p y = p x at e
    change y.val ∈ U (p x)
    rw [← e]
    exact fit _
  · intro i j ne
    exact disjoint_image_of_injective Subtype.val_injective
      (disjoint_left.mpr fun _ a b => ne (Subtype.ext (a.symm.trans b)))
  exact fun x m => mem_iUnion.mpr ⟨⟨_,mem_range_self (⟨x,m⟩ : L)⟩,(⟨x,m⟩ : L),rfl,rfl⟩

theorem open_parts [Countable ι] {A V : ι → Set X}
    (c : ∀ i, IsClosed (A i)) (o : ∀ i, IsOpen (V i)) (h : ∀ i, A i ⊆ V i)
    (d : ∀ i j, i ≠ j → Disjoint (A i) (V j)) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i) ∧ A i ⊆ W i ∧ closure (W i) ⊆ V i) ∧
      Pairwise fun i j => Disjoint (W i) (W j) := by
  obtain ⟨n,k⟩ := Countable.exists_injective_nat ι
  choose P op a s using fun i => normal_exists_closure_subset (c i) (o i) (h i)
  let L (i) := n ⁻¹' Iio (n i)
  let W (i) := P i \ ⋃ j ∈ L i, closure (P j)
  have q {i j} (lt : n i < n j) : Disjoint (W i) (W j) :=
    disjoint_left.mpr fun _ y z => z.2 (mem_iUnion₂.mpr ⟨i,lt,subset_closure y.1⟩)
  refine ⟨W,?_,fun i j ne => (lt_or_gt_of_ne (k.ne ne)).elim q (fun l => (q l).symm)⟩
  intro i
  have f : (L i).Finite := (finite_Iio _).preimage k.injOn
  refine ⟨(op i).sdiff (f.isClosed_biUnion fun _ _ => isClosed_closure),?_,
    (closure_mono sdiff_subset).trans (s _)⟩
  intro x m
  refine ⟨a i m,?_⟩
  intro b
  obtain ⟨j,p,t⟩ := mem_iUnion₂.mp b
  have l : n j < n i := p
  exact disjoint_left.mp (d i j (fun e => l.ne (congrArg n e.symm))) m (s j t)

theorem finite_rooms [Finite ι] {A V : ι → Set X}
    (c : ∀ i, IsClosed (A i)) (o : ∀ i, IsOpen (V i)) (h : ∀ i, A i ⊆ V i)
    (d : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i) ∧ A i ⊆ W i ∧ closure (W i) ⊆ V i) ∧
      Pairwise fun i j => Disjoint (W i) (W j) := by
  obtain ⟨U,u,dis⟩ := Continuation.separate_closed c d
  choose W op sub bound using fun i => normal_exists_closure_subset (c i)
    ((o i).inter (u i).1) (subset_inter (h i) (u i).2)
  have inside (i) : W i ⊆ U i := subset_closure.trans ((bound i).trans inter_subset_right)
  exact ⟨W,fun i => ⟨op i,sub i,(bound i).trans inter_subset_left⟩,
    fun i j ne => (dis ne).mono (inside i) (inside j)⟩

end
end Tame.Clear

end
