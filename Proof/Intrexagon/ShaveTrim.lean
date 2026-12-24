module

public import Intrexagon.ShaveSurface

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H : Space ≃ₜ R3} {S U : Set Space} {a b u v t l r : ℝ}
  {I O L P : Set Sphere} {M N : Set R3} {d e g : Plane → R3}
open Tame.Cut
open Poly Square
variable {g : R3 → R3} {x y : R3}

theorem cap_new {V X : Set R3} {h k : Plane → R3} (p : Round V)
    (a : Disk h) (b : Disk k) (c : Disjoint (panel h) (panel k))
    (i : panel h ⊆ V) (j : panel k ⊆ V)
    (w : ∀ y ∈ V ∩ X, y ∈ panel h ∪ panel k) :
    ∃ M, Capped V M h k ∧ IsClosed M ∧ M ∩ X ⊆ seam h ∪ seam k := by
  obtain ⟨d,g,m⟩ := p.other a i
  obtain ⟨e,t,n⟩ := p.other b j
  have q := (show Ends V h d k e from ⟨⟨g,m⟩,⟨t,n⟩,c⟩).capped
  refine ⟨_,q,g.b.compact.isClosed.inter t.b.compact.isClosed,?_⟩
  rintro y ⟨s,x⟩
  exact (w _ ⟨q.wall s,x⟩).imp (fun h => q.front.subset ⟨h,s⟩)
    (fun k => q.rear.subset ⟨k,s⟩)

theorem Trim.prescribe {h k : Plane → R3} (q : Trim K H S I O L P a b d e M)
    (o : IsOpen U) (u : shell d e M ⊆ H '' U) (i : Disk h) (j : Disk k)
    (ha : H (K.curve a) ∈ face h) (kb : H (K.curve b) ∈ face k)
    (l : panel h ⊆ panel d) (r : panel k ⊆ panel e) :
    ∃ L' P' M', Trim K H S I O L' P' a b h k M' ∧ shell h k M' ⊆ H '' U := by
  let V := shell d e M
  let X := H '' (OnePoint.some ⁻¹' closure O)
  have sub : panel h ⊆ V := l.trans q.cut.new.sub
  have sub' : panel k ⊆ V := r.trans q.cut.new.swap.sub
  have t : V ∩ H '' range K.curve ⊆ face h ∪ face k := by
    rintro y ⟨m,n⟩
    rcases q.cut.through.only _ m n with v|v
    · exact Or.inl (v.symm ▸ ha)
    exact Or.inr (v.symm ▸ kb)
  have s := q.small.split
  rw [reduced,placed] at s
  obtain ⟨φ,sg,_,right⟩ := s.sign
  have w : ∀ x, Sides.Signed V (φ ∘ place H) x := by
    have v := open_sign (place_open H) sg
    rwa [(place_inj H).preimage_image] at v
  obtain ⟨G,b₁,t₁,eq,off,pos⟩ := shrink_caps q.cut.new.round w i j sub sub'
    (H.isOpenMap _ o) u ((Ray.knot_compact K).image H.continuous).isClosed t
  have thru := q.cut.through.preserve b₁ off
  have x (y) (m : y ∈ G '' V ∩ X) : y ∈ panel h ∪ panel k := by
    apply (pos _ m.1).resolve_right
    have c : place H y ∈ closure O := by
      obtain ⟨z,n,e⟩ := m.2
      rw [← e,place_apply]
      exact n
    rcases s.right.edge.subset (closure_mono q.guard c) with v|v
    · simp [right _ v]
    simp [((sg _).1 v).1]
  have keep : panel h ∪ panel k ⊆ G '' V := fun y m =>
    ⟨y,union_subset sub sub' m,eq m⟩
  obtain ⟨N,z,closed,rim⟩ := cap_new thru.round i j (q.cut.new.sep.mono l r)
    (subset_union_left.trans keep) (subset_union_right.trans keep) x
  have free : Disjoint N (H '' range K.curve) := by
    refine disjoint_left.mpr fun y m n => ?_
    rcases thru.only _ (z.wall m) n with h|h
    · exact disjoint_right.mp z.miss m (h.symm ▸ ha)
    exact disjoint_right.mp z.swap.miss m (h.symm ▸ kb)
  have v : G '' V = shell h k N := z.union
  rw [v] at z t₁
  have sl : Sleeve (H '' range K.curve) (H '' S) X (H (K.curve a)) (H (K.curve b)) h k N :=
    ⟨q.cut.old,q.cut.side,l.trans q.cut.front,r.trans q.cut.back,ha,kb,closed,z,rim,free⟩
  obtain ⟨L',P',p⟩ := placed_cell q.old.made sl.through q.old.lt q.old.short
  exact ⟨_,_,_,⟨q.old,sl,p⟩,t₁⟩

end
end Tame.Subdivision

end
