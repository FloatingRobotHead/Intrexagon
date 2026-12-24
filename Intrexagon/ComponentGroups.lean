module

public import Intrexagon.WeightedPulse
public import Tame.Continuation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Topology Function
noncomputable section

variable {X : Type} [MetricSpace X]

structure PiecesOn {ι : Type} (B C : Set X) (W : ι → Set X) : Prop where
  comp : ∀ i, IsCompact (W i)
  comp' : ∀ i, IsCompact (C \ W i)
  sub : ∀ i, W i ⊆ C
  dis : Pairwise fun i j => Disjoint (W i) (W j)
  cover : B ⊆ ⋃ i, W i

theorem groups {Y : Type} {B C : Set X} (c : IsCompact C) (m : B ⊆ C)
    (U : Y → Set X) (op : ∀ y, IsOpen (U y))
    (h : ∀ x : C, x.val ∈ B → ∃ y, connectedComponent x ⊆ Subtype.val ⁻¹' U y) :
    ∃ ι : Type, Countable ι ∧ ∃ (W : ι → Set X) (n : ι → Y),
      PiecesOn B C W ∧ ∀ i, W i ⊆ U (n i) := by
  let _ := isCompact_iff_compactSpace.mp c
  let P : Set C := Subtype.val ⁻¹' B
  choose n good using fun x : P => h x x.property
  choose V cv hit sub using fun x : P =>
    Continuation.clopen_between x.val ((op _).preimage continuous_subtype_val) (good x)
  obtain ⟨S,ct,W,w,d,b⟩ := Continuation.clopen_pieces (HereditarilyLindelofSpace.isLindelof P)
    cv (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hit _⟩)
  refine ⟨S,ct.to_subtype,fun i => Subtype.val '' W i,fun i => n i.val,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun i => (w i).1.isClosed.isCompact.image continuous_subtype_val
  · intro i
    simpa only [image_compl_eq_range_sdiff_image Subtype.val_injective,Subtype.range_coe] using
      (w i).1.compl.isClosed.isCompact.image continuous_subtype_val
  · exact fun _ => image_subset_iff.mpr fun x _ => x.property
  · exact fun _ _ ne => disjoint_image_of_injective Subtype.val_injective (d ne)
  · intro x hx
    obtain ⟨i,a⟩ := mem_iUnion.mp (b (show (⟨x,m hx⟩ : C) ∈ P from hx))
    exact mem_iUnion.mpr ⟨i,_,a,rfl⟩
  exact fun i => image_subset_iff.mpr ((w i).2.trans (sub _))

end
end Tame.Clear

end
