module

public import Intrexagon.LayerWall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S U : Set Space} {a b u v t l r : ℝ}
  {I O L P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly WeakSakuma.Radial
variable {m : ℤ} {s : ℝ} {R Z : Domain → Sphere} {x : Sphere}
abbrev caps (H : Space ≃ₜ R3) (d e : Plane → R3) := pane H d ∪ pane H e

theorem ends_sub : ends H d e ⊆ caps H d e :=
  union_subset_union (image_mono (face_sub _)) (image_mono (face_sub _))

namespace Trim
variable (q : Trim K H S I O L P a b d e M)
include q

theorem both : surface S ∩ surface (reduced H d e M) = caps H d e :=
  Subset.antisymm (fun _ i => q.rim.subset ⟨i.2,q.old.split.right.limit i.1⟩)
    (subset_inter q.on_surface (q.rim.symm.subset.trans inter_subset_left))

theorem inner_eq (p : Solid H R L O d e s) : R '' OpenTube = (L ∪ O) ∪ ends H d e := by
  rw [image_inner p.fit.inj,p.fit.image,q.wall p]
  apply Subset.antisymm
  · rintro y ⟨m,n⟩
    refine or_iff_not_imp_right.mpr fun w => ?_
    rcases m with t|t
    · exact Or.inl ((q.small.split.left.edge.subset t).resolve_right (fun i => n ⟨Or.inl i,w⟩))
    exact Or.inr ((q.old.split.right.edge.subset t).resolve_right (fun i => n ⟨Or.inr i,w⟩))
  rintro y ((i|i)|i)
  · exact ⟨Or.inl (subset_closure i),fun n => n.1.elim
      (disjoint_left.mp q.small.split.miss i) (disjoint_left.mp q.old.split.miss (q.sub i))⟩
  · exact ⟨Or.inr (subset_closure i),fun n => n.1.elim
      (disjoint_left.mp q.small.split.swap.miss (q.guard i)) (disjoint_left.mp q.old.split.swap.miss i)⟩
  exact ⟨Or.inl (q.meet.symm.subset (ends_sub i)).1,fun n => n.2 i⟩

theorem layer_eq (p : Solid H R L O d e s) :
    (R '' OpenTube)ᶜ ∪ caps H d e = closure I \ L := by
  rw [q.inner_eq p,q.old.split.opposite]
  apply Subset.antisymm
  · rintro x (n|i)
    · exact ⟨fun o => n (Or.inl (Or.inr o)),fun l => n (Or.inl (Or.inl l))⟩
    obtain ⟨m,t⟩ := q.both.symm.subset i
    exact ⟨disjoint_right.mp q.old.split.swap.miss m,disjoint_right.mp q.small.split.miss t⟩
  rintro x ⟨n,o⟩
  exact or_iff_not_imp_left.mpr fun r => ends_sub
    ((not_not.mp r).resolve_left (not_or.mpr ⟨o,n⟩))

theorem between (p : Solid H R L O d e s) (h : Exterior R Z m) :
    ∃ f, Between (surface S) (surface (reduced H d e M)) (closure I \ L) f := by
  obtain ⟨g,t⟩ := h.between
  have c := (flank_compact.image_of_continuousOn
    (p.parts.second.full.cont.mono (show flank ⊆ box from fun _ v => v.1))).isClosed
  rw [q.west_wall p,q.east_wall p] at t
  rw [q.west_wall p] at c
  have k := (pane_closed H q.cut.new.left).union (pane_closed H q.cut.new.right)
  have j : (R '' OpenTube)ᶜ ∩ caps H d e ⊆
      (surface S \ ends H d e) ∩ (surface (reduced H d e M) \ ends H d e) := by
    rw [q.inner_eq p]
    rintro x ⟨n,l⟩
    obtain ⟨a,b⟩ := q.both.symm.subset l
    exact ⟨⟨a,fun i => n (Or.inr i)⟩,b,fun i => n (Or.inr i)⟩
  have l := t.add c k j
  have a : ∀ {U : Set Sphere}, caps H d e ⊆ U → U \ ends H d e ∪ caps H d e = U := by
    intro U u
    exact Subset.antisymm (union_subset sdiff_subset u) fun _ i => or_iff_not_imp_right.mpr
      fun n => ⟨i,fun r => n (ends_sub r)⟩
  change IsClosed (caps H d e) at k
  rw [a q.on_surface,a (q.both.symm.subset.trans inter_subset_right),q.layer_eq p] at l
  exact l

end Trim

end
end Tame.Subdivision

end
