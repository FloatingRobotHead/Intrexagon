module

public import Intrexagon.SubdivisionReady

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H : Space ≃ₜ R3} {S D : Set Space} {a b u v t l r : ℝ}
  {I O A B L R P Q : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {X Y C : Set R3} {h k i j : Plane → R3} {x y : R3} {ε : ℝ}
attribute [local instance] Double.metric

theorem Ready.join (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (p : Ready K H (Piece H f d) L P a t ε) (v : Ready K H (Piece H f e) R Q t b ε) :
    Ready K H S I O a b ε := by
  obtain ⟨X,x,A,i,left⟩ := p
  obtain ⟨B,j,Y,y,right⟩ := v
  have d' := c.cap.b.compact.isClosed.isOpen_compl.mem_nhds
    (disjoint_left.mp c.cap.miss c.mark)
  have e' := c.cap.a.compact.isClosed.isOpen_compl.mem_nhds
    (disjoint_left.mp c.cap.symm.miss c.next)
  have m := c.cap.a.compact.isClosed.isOpen_compl.mem_nhds
    (disjoint_left.mp c.front.miss c.middle)
  obtain ⟨u,ud,um,us,un⟩ := available c.front.round (c.front.left (face_sub _ c.middle))
    (inter_mem (inter_mem i j) m)
  have ui : panel u ⊆ face f := fun _ h => c.front.out (us h) (un h).2
  have u0 : EndAt K H (Piece H f d) t A u :=
    ⟨ud,um,by rw [Piece,image_preimage_eq _ H.surjective]; exact us,un.trans
      (inter_subset_left.trans inter_subset_left)⟩
  have u1 : EndAt K H (Piece H f e) t B u :=
    ⟨ud,um,by rw [Piece,image_preimage_eq _ H.surjective]; exact (ui.trans (face_sub _)).trans subset_union_left,
      un.trans (inter_subset_left.trans inter_subset_right)⟩
  refine ⟨_,inter_mem x d',_,inter_mem y e',?_⟩
  intro h k r w
  have l : panel h ⊆ face d := fun _ n => c.cap.out (r.sub n) (r.size n).2
  have g : panel k ⊆ face e := fun _ n => c.cap.symm.out (w.sub n) (w.size n).2
  have h0 : EndAt K H (Piece H f d) a X h := by
    refine ⟨r.disk,r.mark,?_,r.size.trans inter_subset_left⟩
    rw [Piece,image_preimage_eq _ H.surjective]
    exact (l.trans (face_sub _)).trans subset_union_right
  have k0 : EndAt K H (Piece H f e) b Y k := by
    refine ⟨w.disk,w.mark,?_,w.size.trans inter_subset_left⟩
    rw [Piece,image_preimage_eq _ H.surjective]
    exact (g.trans (face_sub _)).trans subset_union_right
  obtain ⟨A,C,M,j,t⟩ := left h u h0 u0
  obtain ⟨B,D,N,z,n⟩ := right u k u1 k0
  exact join_chains s c q j z l g ui t n

theorem anchored (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (p : Cell K H (Piece H f d) L P a t) (q : Cell K H (Piece H f e) R Q t b)
    (m : PL.Made G) (u : EqOn G H S) (v : EqOn G H (Piece H f d)) (w : EqOn G H (Piece H f e))
    (left : Ready K G (Piece H f d) L P a t ε)
    (right : Ready K G (Piece H f e) R Q t b ε) : Ready K G S I O a b ε := by
  have old := s.rechart m u
  have l := p.rechart m v
  have r := q.rechart m w
  have i : Piece G f d = Piece H f d := pre_eq v
  have j : Piece G f e = Piece H f e := pre_eq w
  rw [← i] at l left
  rw [← j] at r right
  have lc := l.links
  have rc := r.links
  rw [Links,Piece,image_preimage_eq _ G.surjective] at lc rc
  have z : SectionAt K G S a t b d e f := by
    refine ⟨old.links,?_,?_,?_,c.disk,?_,c.border,?_,lc,rc⟩
    · rw [u.image_eq]; exact c.cap
    · rw [u (Links.first s.links)]; exact c.mark
    · rw [u (Links.last s.links)]; exact c.next
    · rw [v (Links.last p.links)]; exact c.middle
    rw [u.image_eq]; exact c.free
  exact Ready.join old z (partition old p.lt q.lt z l r) left right

end
end Tame.Subdivision

end
