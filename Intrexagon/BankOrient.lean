module

public import Intrexagon.BankConnected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Banks
open Set Function Topology Filter Metric Sides
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S U V A B W : Set X} {x : X} {f : X → ℝ}
variable [PreconnectedSpace X]

theorem positive (c : IsConnected S) (s : ∀ x, Signed S f x) (t : ∀ x ∈ S, Two S x) :
    Bank S {x | 0 < f x} := by
  have o := Coat.opens s
  have e : closure {x | 0 < f x} = {x | 0 < f x} ∪ S := by
    refine Subset.antisymm ?_ (union_subset subset_closure ?_)
    · intro x m
      refine or_iff_not_imp_right.mpr fun n => ?_
      obtain ⟨y,p,q⟩ := mem_closure_iff_nhds.mp m _ ((s x).2 n).2
      exact show 0 < f x by rw [← p]; exact q
    intro x m
    apply mem_closure_iff_nhds.mpr
    intro D h
    obtain ⟨y,u,v⟩ := (((s x).1 m).2.1.and_eventually (eventually_mem_set.mpr h)).exists
    exact ⟨y,v,show 0 < f y by rw [u]; exact one_pos⟩
  have a : Disjoint {x | 0 < f x} S :=
    disjoint_left.mpr (fun y m n => (show 0 < f y from m).ne' ((s y).1 n).1)
  have l := fun x m => local_positive s (t x m) m
  exact ⟨o,connected_of_near c o e a l,e,l⟩

theorem separate (c : IsConnected S) (s : ∀ x, Signed S f x) (t : ∀ x ∈ S, Two S x) :
    Split S {x | 0 < f x} {x | f x < 0} := by
  have n := positive c (fun x => (s x).neg) t
  simp only [Pi.neg_apply,neg_pos] at n
  refine ⟨positive c s t,n,disjoint_left.mpr (fun x i j => lt_asymm (show 0 < f x from i) j),?_⟩
  ext x
  simp only [mem_compl_iff,mem_union,mem_ofPred_eq]
  constructor
  · intro h
    exact (lt_or_gt_of_ne ((s x).out h)).symm
  intro h m
  rw [((s x).1 m).1] at h
  exact h.elim (lt_irrefl _) (lt_irrefl _)

omit [PreconnectedSpace X] in
theorem Split.recognize (p : Split S A B) (o : IsOpen U) (c : IsPreconnected U)
    (e : closure U = U ∪ S) (n : Disjoint U S) (i : (U ∩ A).Nonempty) : A = U := by
  obtain ⟨x,u,v⟩ := i
  refine Subset.antisymm (Poly.fills p.left.connected ⟨x,v,u⟩ ?_
    (fun _ m => mem_nhdsWithin_of_mem_nhds (o.mem_nhds m.2))) (p.fills c n ⟨x,u,v⟩)
  exact fun _ m => (e.subset m.1).resolve_right (disjoint_left.mp p.miss m.2)

omit [PreconnectedSpace X] in
theorem Split.choose_side (p : Split S A B) (o : IsOpen U) (c : IsConnected U)
    (e : closure U = U ∪ S) (n : Disjoint U S) : Split S U (closure U)ᶜ := by
  obtain ⟨x,u⟩ := c.1
  rcases p.out (disjoint_left.mp n u) with i|i
  · have a := p.recognize o c.2 e n ⟨x,u,i⟩
    subst A
    rwa [p.opposite,compl_compl]
  have b := p.swap.recognize o c.2 e n ⟨x,u,i⟩
  subst B
  rw [p.swap.opposite,compl_compl]
  exact p.swap

end
end Tame.Banks

end
