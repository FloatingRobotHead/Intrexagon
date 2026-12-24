module

public import Intrexagon.MatchUnion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b v t l r : ℝ}
  {I O L R P Q : Set Sphere} {d e f : Plane → R3} {w k : R3 → Sphere} {h j : Sphere → Sphere}
  {x : R3}
open Tame.Cut
variable {d' e' f' : Plane → R3}
variable {w₁ w₂ : R3 → Sphere}

theorem Centered.pane_eq (p : Centered d x d') (H : Space ≃ₜ R3) : pane H d' = pane H d := by
  rw [pane,pane,p.panel_eq]

theorem cut_aligned (p : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q) :
    ∃ w, Aligned K S I L R (surface (Piece H f d)) (surface (Piece H f e)) a t b w := by
  obtain ⟨d',c⟩ := center p.cap.a p.mark
  obtain ⟨e',k⟩ := center p.cap.b p.next
  obtain ⟨f',j⟩ := center p.disk p.middle
  have l := q.left
  have r := q.right
  rw [union_comm,← j.pane_eq H,← c.pane_eq H] at l
  rw [union_comm,← j.pane_eq H,← k.pane_eq H] at r
  obtain ⟨w₁,s⟩ := half_chart (Centered.pair p.front.toPair j c) l
  obtain ⟨w₂,h⟩ := half_chart (Centered.pair p.swap.front.toPair j k) r
  have m : pane H d' ∪ pane H e' = surface S := by
    rw [c.pane_eq H,k.pane_eq H,← place_image H S,p.cap.union,image_union]
  rw [piece_eq,piece_eq,union_comm (pane H d),union_comm (pane H e),
    ← j.pane_eq H,← c.pane_eq H,← k.pane_eq H]
  exact align s h (q.meet.trans (j.pane_eq H).symm) q.cover m c.center j.center k.center

structure Division (K : Knot) (H : Space ≃ₜ R3) (S S₁ S₂ : Set Space)
    (I L R P Q : Set Sphere) (a t b : ℝ) (w : R3 → Sphere) : Prop where
  left : Cell K H S₁ L P a t
  right : Cell K H S₂ R Q t b
  bound₁ : t-a ≤ 3/4*(b-a)
  bound₂ : b-t ≤ 3/4*(b-a)
  cover : closure L ∪ closure R = closure I
  seam : closure L ∩ closure R ⊆ surface S₁ ∩ surface S₂
  old : surface S ⊆ surface S₁ ∪ surface S₂
  aligned : Aligned K S I L R (surface S₁) (surface S₂) a t b w

theorem divide (s : Cell K H S I O a b) (p : ∀ t, View.BoxAt K t) :
    ∃ J S₁ S₂ L R P Q t w, Division K J S S₁ S₂ I L R P Q a t b w := by
  have h := s.lt
  obtain ⟨t,⟨m,n⟩,J,d,e,f,L,P,R,Q,_,_,_,i,l,r,q⟩ :=
    s.divide_fixed p (View.links_fence s.links) (l:=(3*a+b)/4) (r:=(a+3*b)/4) (by linarith) (by linarith) (by linarith)
  obtain ⟨w,v⟩ := cut_aligned i q
  refine ⟨J,_,_,_,_,_,_,t,w,l,r,by linarith,by linarith,q.cover,?_,?_,v⟩
  · rw [q.meet,piece_eq,piece_eq]
    exact subset_inter subset_union_right subset_union_right
  rw [piece_eq,piece_eq,← place_image J S,i.cap.union,image_union]
  exact union_subset_union subset_union_left subset_union_left

end
end Tame.Matching

end
