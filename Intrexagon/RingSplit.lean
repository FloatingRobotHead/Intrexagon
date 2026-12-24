module

public import Intrexagon.RingCut
public import Intrexagon.PassFollow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T D K : Set R3} {x y : R3} {F : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

structure Slice (K S : Set R3) (x y z : R3) (a b d : Plane → R3) : Prop where
  old : Through K S x y
  cap : Divide S a b
  mark : x ∈ face a
  next : y ∈ face b
  disk : Disk d
  middle : z ∈ face d
  border : EqOn d a Poly.edge
  free : Disjoint (face d) S
  left : Through K (panel d ∪ panel a) x z
  right : Through K (panel d ∪ panel b) z y

theorem Slice.swap (q : Slice K S x y z a b d) : Slice K S y x z b a d :=
  ⟨q.old.symm,q.cap.symm,q.next,q.mark,q.disk,q.middle,q.border.trans q.cap.eq,q.free,
    q.right.symm,q.left.symm⟩

theorem Slice.front (q : Slice K S x y z a b d) : Divide (panel d ∪ panel a) d a :=
  ⟨⟨q.disk,q.cap.a,q.border,q.free.mono_right ((face_sub _).trans q.cap.left)⟩,rfl⟩

theorem slice (p : Cyclic K) (c : IsClosed K) (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (j : Apart S u v) : ∃ a b d, Slice K S x y v a b d := by
  obtain ⟨B,C,q,_,_,n,w,_,e⟩ := clean_rings p c s t k isOpen_univ (subset_univ _) isOpen_univ
    Subset.rfl (fun _ _ _ _ _ _ => subset_univ _)
  have m := j.inter q.round.connected q.first.sheet q.last.sheet
  rw [inter_comm] at w n m
  obtain ⟨d,g,b,a,f,l⟩ := first_cap q.symm s n w m
  have h := e.flip.sides q.symm f.fixed l f.clear f.end_s
  have h' := f.opposite p h
  have r : First K B S v u y x d g a b :=
    ⟨q.symm,s.symm,n,f.fixed,f.other.symm,f.match_rim.trans f.other.eq,f.free,f.end_s,h'⟩
  exact ⟨a,b,d,s,f.other.symm,h',f.end_t,f.fixed.a,h,r.match_rim,f.free,(r.merged p h).symm,
    f.merged p h⟩

end
end Tame.Cut

end
