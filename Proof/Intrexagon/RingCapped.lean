module

public import Intrexagon.RingBelt

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S : Set R3} {x y : R3} {a b d e : Plane → R3}
variable {z : R3}

variable {W : Set R3}

structure Capped (S W : Set R3) (d a : Plane → R3) : Prop where
  round : Round S
  left : Disk d
  right : Disk a
  sep : Disjoint (panel d) (panel a)
  front : panel d ∩ W = seam d
  rear : panel a ∩ W = seam a
  union : S = panel d ∪ panel a ∪ W

theorem Ends.capped (p : Ends S d e a b) : Capped S (belt e b) d a :=
  ⟨p.left.round,p.left.a,p.right.a,p.sep,p.outer,by rw [belt,inter_comm (panel e)]; exact p.swap.outer,
    by rw [p.left.union,p.cover,union_assoc]⟩

theorem Capped.swap (p : Capped S W d a) : Capped S W a d :=
  ⟨p.round,p.right,p.left,p.sep.symm,p.rear,p.front,p.union.trans (by rw [union_comm (panel d)])⟩

theorem Capped.sub (p : Capped S W d a) : panel d ⊆ S :=
  (subset_union_left.trans subset_union_left).trans p.union.symm.subset

theorem Capped.wall (p : Capped S W d a) : W ⊆ S :=
  subset_union_right.trans p.union.symm.subset

theorem Capped.miss (p : Capped S W d a) : Disjoint (face d) W :=
  disjoint_left.mpr fun _ i j => disjoint_left.mp p.left.exclude i (p.front.subset ⟨face_sub _ i,j⟩)

theorem Capped.cut (p : Capped S W d a) :
    ∃ e, Divide S d e ∧ panel e = panel a ∪ W := by
  obtain ⟨e,q,t⟩ := p.round.other p.left p.sub
  have s : Divide S d e := ⟨q,t⟩
  refine ⟨e,s,Subset.antisymm ?_ ?_⟩
  · intro z h
    rcases p.union.subset (s.right h) with (k|k)|k
    · exact Or.inr (p.front.symm.subset (s.boundary.subset ⟨k,h⟩)).2
    · exact Or.inl k
    exact Or.inr k
  intro z h
  have n : z ∉ face d := by
    intro b
    exact h.elim (disjoint_left.mp p.sep (face_sub _ b)) (disjoint_left.mp p.miss b)
  exact of_not_not fun y => n (s.out (h.elim (fun i => p.swap.sub i) (fun i => p.wall i)) y)

theorem Capped.at_mark (p : Capped S W d a) (m : x ∈ face d) : SameAt S (panel d) x := by
  obtain ⟨e,q,_⟩ := p.cut
  exact q.near m

end
end Tame.Cut

end
