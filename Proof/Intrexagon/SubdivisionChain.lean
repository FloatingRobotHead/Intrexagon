module

public import Intrexagon.SubdivisionContact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {I O A B L R P Q : Set Sphere} {M N : Set R3} {d e f : Plane → R3}
open Tame.Cut
open Poly
variable {V X Z : Set R3} {h k i j : Plane → R3} {x y : R3} {ε : ℝ}
attribute [local instance] Double.metric
variable {L' R' P' Q' : Set Sphere}

inductive Chain (K : Knot) (H : Space ≃ₜ R3) (ε : ℝ) :
    Set Space → Set Sphere → Set Sphere → ℝ → ℝ → (Plane → R3) → (Plane → R3) → Prop
| leaf {S : Set Space} {I O : Set Sphere} {a b : ℝ} {h k : Plane → R3}
    (s : Cell K H S I O a b) (m : ∀ x ∈ closure I, ∀ y ∈ closure I, dist x y < ε) :
    Chain K H ε S I O a b h k
| step {S : Set Space} {I O L P R Q : Set Sphere} {a t b : ℝ} {d e f h k : Plane → R3}
    (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (left : Disjoint (panel h) (panel f)) (right : Disjoint (panel f) (panel k))
    (l : Chain K H ε (Piece H f d) L P a t h f)
    (r : Chain K H ε (Piece H f e) R Q t b f k) :
    Chain K H ε S I O a b h k

theorem trim_of_contact (s : Cell K H S I O a b)
    (p : Through (H '' range K.curve) V (H (K.curve a)) (H (K.curve b)))
    (u : Disk h) (v : Disk k) (z : Disjoint (panel h) (panel k))
    (l : panel h ⊆ H '' S) (r : panel k ⊆ H '' S) (l' : panel h ⊆ V) (r' : panel k ⊆ V)
    (m : H (K.curve a) ∈ face h) (n : H (K.curve b) ∈ face k)
    (w : ∀ x ∈ V, place H x ∈ closure O → x ∈ panel h ∪ panel k) :
    ∃ L P M, Trim K H S I O L P a b h k M ∧ shell h k M = V := by
  obtain ⟨M,j,c,t⟩ := cap_new (X := H '' (OnePoint.some ⁻¹' closure O)) p.round u v z
    l' r' (fun _ h => w _ h.1 (place_out.mpr h.2))
  have free : Disjoint M (H '' range K.curve) := by
    refine disjoint_left.mpr fun x h y => ?_
    rcases p.only _ (j.wall h) y with r|r
    · exact disjoint_right.mp j.miss h (r.symm ▸ m)
    exact disjoint_right.mp j.swap.miss h (r.symm ▸ n)
  have eq : V = shell h k M := j.union
  rw [eq] at j
  have sl : Sleeve (H '' range K.curve) (H '' S) (H '' (OnePoint.some ⁻¹' closure O))
      (H (K.curve a)) (H (K.curve b)) h k M :=
    ⟨s.links,s.sector.side H,l,r,m,n,c,j,t,free⟩
  obtain ⟨L,P,y⟩ := placed_cell s.made sl.through s.lt s.short
  exact ⟨_,_,_,⟨s,sl,y⟩,eq.symm⟩

theorem join_chains (s : Cell K H S I O a b) (c : SectionAt K H S a t b d e f)
    (q : Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q)
    (p : Trim K H (Piece H f d) L P L' P' a t h i M)
    (v : Trim K H (Piece H f e) R Q R' Q' t b i k N)
    (ha : panel h ⊆ face d) (kb : panel k ⊆ face e) (mi : panel i ⊆ face f)
    (u : Chain K H ε (reduced H h i M) L' P' a t h i)
    (w : Chain K H ε (reduced H i k N) R' Q' t b i k) :
    ∃ A B Z, Trim K H S I O A B a b h k Z ∧ Chain K H ε (reduced H h k Z) A B a b h k := by
  have dis := c.cap.dis.mono ha kb
  obtain ⟨d₁,d₂,y,eq,eq',j,l⟩ := join_at_disk p.cut.new v.cut.new p.cut.through
    v.cut.through p.cut.start v.cut.finish p.cut.finish (meet_common c q p v ha) dis
  have n : panel d₁ ∪ panel d₂ ⊆ shell h i M ∪ shell i k N :=
    union_subset_union (subset_union_right.trans eq.subset) (subset_union_right.trans eq'.subset)
  obtain ⟨A,B,Z,r,m⟩ := trim_of_contact s y.old p.cut.new.left v.cut.new.right dis
    ((ha.trans (face_sub _)).trans c.cap.left) ((kb.trans (face_sub _)).trans c.cap.right)
    (j.trans subset_union_left) (l.trans subset_union_right) p.cut.start v.cut.finish
    (fun _ h => old_contact s c q p v mi (n h))
  have cr : SectionAt K H (reduced H h k Z) a t b d₁ d₂ i := by
    rw [SectionAt,reduced,image_preimage_eq _ H.surjective,m]
    exact y
  have x := p.small
  have z := v.small
  rw [reduced,← eq] at x u
  rw [reduced,← eq'] at z w
  exact ⟨A,B,Z,r,Chain.step r.small cr (partition r.small p.old.lt v.old.lt cr x z)
    p.cut.new.sep v.cut.new.sep u w⟩

end
end Tame.Subdivision

end
