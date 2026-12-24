module

public import Intrexagon.SubdivisionChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section
variable {S T K M N : Set R3} {x y z : R3} {h i k d e : Plane → R3}

theorem join_at_disk (p : Capped S M h i) (q : Capped T N i k)
    (a : Through K S x z) (b : Through K T z y) (l : x ∈ face h)
    (r : y ∈ face k) (m : z ∈ face i) (e : S ∩ T ⊆ panel i)
    (t : Disjoint (panel h) (panel k)) :
    ∃ d g, Slice K (panel d ∪ panel g) x y z d g i ∧
      panel i ∪ panel d = S ∧ panel i ∪ panel g = T ∧
      panel h ⊆ panel d ∧ panel k ⊆ panel g := by
  obtain ⟨d,u,w⟩ := p.swap.cut
  obtain ⟨g,v,j⟩ := q.cut
  have dis : Disjoint (face d) (panel g) := disjoint_left.mpr fun _ x y =>
    disjoint_left.mp u.symm.miss x (e ⟨u.right (face_sub _ x),v.right y⟩)
  have cut : Divide (panel d ∪ panel g) d g :=
    ⟨⟨u.b,v.b,u.eq.symm.trans v.eq,dis.mono_right (face_sub _)⟩,rfl⟩
  have hd : panel h ⊆ panel d := w.symm ▸ subset_union_left
  have kg : panel k ⊆ panel g := j.symm ▸ subset_union_left
  have xi := disjoint_left.mp p.sep (face_sub _ l)
  have yi := disjoint_right.mp q.sep (face_sub _ r)
  have x0 := u.symm.out (p.sub (face_sub _ l)) xi
  have y0 := v.symm.out (q.swap.sub (face_sub _ r)) yi
  have free : Disjoint (face i) (panel d ∪ panel g) := disjoint_union_right.mpr ⟨u.miss,v.miss⟩
  have new : Through K (panel d ∪ panel g) x y := by
    refine ⟨cut.round,fun e => disjoint_left.mp t (face_sub _ l) (e.symm ▸ face_sub _ r),
      a.first.transfer ((u.symm.near x0).trans (cut.near x0).symm),
      b.last.transfer ((v.symm.near y0).trans (cut.symm.near y0).symm),?_⟩
    intro w n s
    have ne : w ≠ z := fun e => disjoint_left.mp free m (e ▸ n)
    exact n.imp (fun h => (a.only _ (u.right h) s).resolve_right ne)
      (fun h => (b.only _ (v.right h) s).resolve_left ne)
  exact ⟨d,g,⟨new,cut,x0,y0,p.right,m,u.eq,free,u.union ▸ a,v.union ▸ b⟩,
    u.union.symm,v.union.symm,hd,kg⟩

end
end Tame.Cut

end
