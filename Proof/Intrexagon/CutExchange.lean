module

public import Intrexagon.CutPass

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T K : Set R3} {x y : R3} {a b d e : Plane → R3}
variable {u v z w : R3}

structure First (K S T : Set R3) (x y u v : R3) (d e a b : Plane → R3) : Prop where
  s : Through K S x y
  t : Through K T u v
  clean : Disjoint (S ∩ T) K
  fixed : Divide S d e
  other : Divide T a b
  match_rim : EqOn d a Poly.edge
  free : Disjoint (face d) T
  end_s : y ∈ face e
  end_t : v ∈ face a

variable (h : First K S T x y u v d e a b)

namespace First

include h
theorem seam_eq : seam d = seam a := seam_match h.match_rim

theorem sub : seam d ⊆ S ∩ T := subset_inter ((seam_sub _).trans h.fixed.left)
  (h.seam_eq.subset.trans ((seam_sub _).trans h.other.left))

theorem clear : Disjoint (seam d) K := h.clean.mono_left h.sub

theorem left_side : x ∈ face d ∨ x ∈ face e :=
  h.fixed.cases h.s.first.sheet (disjoint_right.mp h.clear h.s.first.knot)

theorem right_side : u ∈ face a ∨ u ∈ face b :=
  h.other.cases h.t.first.sheet (h.seam_eq ▸ disjoint_right.mp h.clear h.t.first.knot)

theorem front : Divide (panel d ∪ panel a) d a :=
  ⟨⟨h.fixed.a,h.other.a,h.match_rim,h.free.mono_right ((face_sub _).trans h.other.left)⟩,rfl⟩

theorem rear : Divide (panel d ∪ panel b) d b :=
  ⟨⟨h.fixed.a,h.other.b,h.match_rim.trans h.other.eq,
    h.free.mono_right ((face_sub _).trans h.other.right)⟩,rfl⟩

theorem hit_fixed (p : z ∈ panel d) (k : z ∈ K) : z = x :=
  (h.s.only _ (h.fixed.left p) k).resolve_right (fun l =>
    disjoint_left.mp h.fixed.symm.miss h.end_s (l ▸ p))

theorem back_excludes (p : z ∈ panel b) (k : z ∈ K) : z = u :=
  (h.t.only _ (h.other.right p) k).resolve_right (fun l =>
    disjoint_left.mp h.other.miss h.end_t (l ▸ p))

theorem left_pass (m : x ∈ face d) : Passage K (panel d ∪ panel a) x :=
  h.s.first.transfer ((h.fixed.near m).trans (h.front.near m).symm)

theorem end_pass : Passage K (panel d ∪ panel a) v :=
  h.t.last.transfer ((h.other.near h.end_t).trans (h.front.symm.near h.end_t).symm)

theorem opposite (p : Cyclic K) (i : x ∈ face d) : u ∈ face b := by
  refine h.right_side.resolve_left fun k => ?_
  have pass : Passage K (panel d ∪ panel b) x :=
    h.s.first.transfer ((h.fixed.near i).trans (h.rear.near i).symm)
  obtain ⟨z,l,m,n⟩ := p.another h.rear.round pass
  have j := l.resolve_left (fun w => n (h.hit_fixed w m))
  exact disjoint_left.mp h.other.miss k ((h.back_excludes j m) ▸ j)

theorem together (p : Cyclic K) (i : x ∈ face e) : u ∈ face a := by
  obtain ⟨z,l,m,n⟩ := p.another h.front.round h.end_pass
  have j := l.resolve_left fun w => disjoint_left.mp h.fixed.symm.miss i ((h.hit_fixed w m) ▸ w)
  have k := (h.t.only _ (h.other.left j) m).resolve_right n
  exact h.other.in_face (k ▸ j) (h.seam_eq ▸ disjoint_right.mp h.clear h.t.first.knot)

theorem merged (p : Cyclic K) (i : x ∈ face d) :
    Through K (panel d ∪ panel a) x v := by
  have n : x ≠ v := fun e => disjoint_left.mp h.free i (e.symm ▸ h.t.last.sheet)
  refine ⟨h.front.round,n,h.left_pass i,h.end_pass,?_⟩
  rintro z (w|w) k
  · exact Or.inl (h.hit_fixed w k)
  exact Or.inr ((h.t.only _ (h.other.left w) k).resolve_left fun l =>
    disjoint_left.mp h.other.symm.miss (h.opposite p i) (l ▸ w))

theorem retained (p : Cyclic K) (i : x ∈ face e) :
    Through K (panel d ∪ panel a) u v := by
  have m := h.together p i
  refine ⟨h.front.round,h.t.ne,
    h.t.first.transfer ((h.other.near m).trans (h.front.symm.near m).symm),h.end_pass,?_⟩
  rintro z (w|w) k
  · exact (disjoint_left.mp h.fixed.symm.miss i ((h.hit_fixed w k) ▸ w)).elim
  exact h.t.only _ (h.other.left w) k

theorem free_disk (i : x ∈ face e) : Disjoint (panel d) K :=
  disjoint_left.mpr fun _ w k => disjoint_left.mp h.fixed.symm.miss i ((h.hit_fixed w k) ▸ w)

end First
end
end Tame.Cut

end
