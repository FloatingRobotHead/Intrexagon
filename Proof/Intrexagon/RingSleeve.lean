module

public import Intrexagon.RingPorts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K : Set R3} {x y : R3} {E F : R3 ≃ₜ R3} {f g : R3 → ℝ}
  {a b d e : Plane → R3}
variable {C : Set (Set R3)} {a' d' : Plane → R3}
variable {u v z w : R3}
variable {W O X Y A B : Set R3}

abbrev shell (d a : Plane → R3) (W : Set R3) := panel d ∪ panel a ∪ W

structure Sleeve (K S O : Set R3) (x y : R3) (d a : Plane → R3) (W : Set R3) : Prop where
  old : Through K S x y
  side : Side S O
  front : panel d ⊆ S
  back : panel a ⊆ S
  start : x ∈ face d
  finish : y ∈ face a
  closed : IsClosed W
  new : Capped (shell d a W) W d a
  rim : W ∩ O ⊆ seam d ∪ seam a
  free : Disjoint W K

theorem Sleeve.swap (p : Sleeve K S O x y d a W) : Sleeve K S O y x a d W :=
  ⟨p.old.symm,p.side,p.back,p.front,p.finish,p.start,p.closed,
    (by rw [shell,union_comm (panel a)]; exact p.new.swap),
    by rw [union_comm]; exact p.rim,p.free⟩

theorem Sleeve.outer (p : Sleeve K S O x y d a W) :
    ∃ A, Capped S A d a ∧ IsClosed A := by
  obtain ⟨e,q,t⟩ := p.old.round.other p.new.left p.front
  obtain ⟨b,f,g⟩ := p.old.round.other p.new.right p.back
  exact ⟨_,(show Ends S d e a b from ⟨⟨q,t⟩,⟨f,g⟩,p.new.sep⟩).capped,
    q.b.compact.isClosed.inter f.b.compact.isClosed⟩

theorem Sleeve.same (p : Sleeve K S O x y d a W) : SameAt S (shell d a W) x := by
  obtain ⟨A,q,_⟩ := p.outer
  exact (q.at_mark p.start).trans (p.new.at_mark p.start).symm

theorem Sleeve.meet (p : Sleeve K S O x y d a W) : shell d a W ∩ O = panel d ∪ panel a := by
  refine Subset.antisymm ?_ (subset_inter subset_union_left ((union_subset p.front p.back).trans p.side.sub))
  rintro z ⟨k|k,i⟩
  · exact k
  exact (p.rim ⟨k,i⟩).imp (fun r => seam_sub _ r) (fun r => seam_sub _ r)

theorem Sleeve.through (p : Sleeve K S O x y d a W) : Through K (shell d a W) x y := by
  have q := p.swap.same
  rw [shell,union_comm (panel a)] at q
  refine ⟨p.new.round,p.old.ne,p.old.first.transfer p.same,p.old.last.transfer q,?_⟩
  rintro z (k|k) i
  · exact p.old.only z ((union_subset p.front p.back) k) i
  exact (disjoint_left.mp p.free k i).elim

theorem Windows.build (w : Windows S O V X Y) (p : Cyclic K) (c : IsClosed K)
    (s : Through K S x y) (t : Through K T u v) (k : Disjoint (S ∩ T) K)
    (o : IsOpen U) (l : T ⊆ U) (g : IsOpen V) (a0 : U ⊆ V)
    (P : Port S V X x y d e) (Q : Port S V Y y x a b)
    (m : S ∩ U ⊆ face d ∪ face a) (i : u ∈ X ∩ O) (j : v ∈ Y ∩ O) :
    ∃ d' a' W, Sleeve K S O x y d' a' W ∧ panel d' ⊆ X ∧ panel a' ⊆ Y ∧
      shell d' a' W ⊆ V := by
  obtain ⟨B,C,D,E,A,F,q,r,h,n,f,ess,ga,ld,la⟩ :=
    w.gap p c s t k o l g a0 (w.room P Q m) i j
  have left : seam D ⊆ face d := fun z u => (m (h (f.sub ld u))).resolve_right
    fun l => disjoint_left.mp w.sep (ga.start u).2 (Q.inside (face_sub _ l)).1
  have right : seam A ⊆ face a := fun z u => (m (h (f.sub la u))).resolve_left
    fun l => disjoint_left.mp w.sep (P.inside (face_sub _ l)).1 (ga.finish u).2
  obtain ⟨d',hd,sd,vd,td,xd⟩ := P.close ess s f n ld left
  obtain ⟨a',ha,sa,va,ta,ya⟩ := Q.close ess.flip s.symm f n la right
  have cp := ga.close s.round hd ha sd sa (subset_inter (vd.trans inter_subset_left) td)
    (subset_inter (va.trans inter_subset_left) ta) w.sep
  have inB : belt E F ⊆ B := inter_subset_left.trans ga.left.right
  have out := w.inside r ga
  refine ⟨d',a',belt E F,⟨s,w.side,td,ta,xd,ya,
    ga.left.b.compact.isClosed.inter ga.right.b.compact.isClosed,cp,?_,?_⟩,
    vd.trans inter_subset_left,va.trans inter_subset_left,union_subset
      (union_subset (vd.trans inter_subset_right) (va.trans inter_subset_right)) (inB.trans r)⟩
  · rw [sd,sa]
    exact fun _ u => (ga.ends.sides.subset u.1).resolve_right (disjoint_right.mp out u.2)
  apply disjoint_left.mpr
  intro z u v
  have no : z ∉ O := disjoint_left.mp out ((ga.ends.sides.subset u).resolve_left
    (fun t => disjoint_left.mp n (t.elim (fun t => f.sub ld t) (fun t => f.sub la t)) v))
  exact (q.only z (inB u) v).elim (fun e => no (e.symm ▸ i.2)) (fun e => no (e.symm ▸ j.2))

end
end Tame.Cut

end
