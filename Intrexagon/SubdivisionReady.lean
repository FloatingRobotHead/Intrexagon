module

public import Intrexagon.SubdivisionSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S D W : Set Space} {a b u v t l r : ℝ}
  {I O L P Q : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {V X Y : Set R3} {h k i j : Plane → R3} {x y : R3} {ε : ℝ}
attribute [local instance] Double.metric

structure EndAt (K : Knot) (H : Space ≃ₜ R3) (S : Set Space) (a : ℝ)
    (X : Set R3) (d : Plane → R3) : Prop where
  disk : Disk d
  mark : H (K.curve a) ∈ face d
  sub : panel d ⊆ H '' S
  size : panel d ⊆ X

def Ready (K : Knot) (H : Space ≃ₜ R3) (S : Set Space)
    (I O : Set Sphere) (a b ε : ℝ) :=
  ∃ X ∈ 𝓝 (H (K.curve a)), ∃ Y ∈ 𝓝 (H (K.curve b)), ∀ d e,
    EndAt K H S a X d → EndAt K H S b Y e →
    ∃ L P M, Trim K H S I O L P a b d e M ∧ Chain K H ε (reduced H d e M) L P a b d e

def Prepared (K : Knot) (H : Space ≃ₜ R3) (S : Set Space)
    (I O : Set Sphere) (a b ε : ℝ) (W : Set Space) :=
  ∃ (J : Space ≃ₜ R3) (D : Set Space), PL.Made J ∧ EqOn J H (S ∪ W) ∧
    Fence K D ∧ S ∪ W ⊆ D ∧ ∀ G : Space ≃ₜ R3, PL.Made G → EqOn G J D → Ready K G S I O a b ε

theorem available (p : Round V) (m : x ∈ V) (u : X ∈ 𝓝 x) :
    ∃ d, Disk d ∧ x ∈ face d ∧ panel d ⊆ V ∧ panel d ⊆ X := by
  obtain ⟨d,e,l,r,t⟩ := patch p m u
  exact ⟨d,l.a,r,l.left,t⟩

theorem eligible (p : Round V) (m : Disk d) (q : panel d ⊆ V) (n : x ∈ face d) :
    ∃ X ∈ 𝓝 x, V ∩ X ⊆ panel d := by
  obtain ⟨e,h,t⟩ := p.other m q
  have r : Divide V d e := ⟨h,t⟩
  exact ⟨_,(r.near n : ∀ᶠ y in 𝓝 x, y ∈ V ↔ y ∈ panel d),fun _ a => a.2.mp a.1⟩

theorem Short.prepared (z : Short K a b ε) (s : Cell K H S I O a b)
    (p : ∀ t, BoxAt K t) (w : Fence K W) : Prepared K H S I O a b ε W := by
  obtain ⟨x,r,t,y,n,j,k,m,g⟩ := z
  obtain ⟨J,L,P,d,e,M,q,u,v,_,_,h⟩ := s.trim_fixed p w isOpen_ball m univ_mem univ_mem
  have f := (links_fence s.links).join w
  have f' := links_fence q.small.links
  refine ⟨J,_,q.old.made,u.union v,f.join f',subset_union_left,?_⟩
  intro G made eq
  have a₀ := eq.mono (show S ⊆ (S ∪ W) ∪ reduced J d e M from
    subset_union_left.trans subset_union_left)
  have b₀ := eq.mono (show reduced J d e M ⊆ _ from subset_union_right)
  have b : shell d e M ⊆ G '' ball x r := by
    intro y l
    obtain ⟨z,w,rfl⟩ := h l
    exact ⟨z,w,b₀ (show z ∈ reduced J d e M from l)⟩
  have a := q.rechart made a₀ b₀
  obtain ⟨X,i,l⟩ := eligible a.cut.old.round a.cut.new.left a.cut.front a.cut.start
  obtain ⟨Y,v,r⟩ := eligible a.cut.old.round a.cut.new.right a.cut.back a.cut.finish
  refine ⟨_,i,_,v,?_⟩
  intro e f j₀ k₀
  obtain ⟨L,P,N,Q,n'⟩ := a.prescribe isOpen_ball b j₀.disk k₀.disk j₀.mark k₀.mark
    ((subset_inter j₀.sub j₀.size).trans l) ((subset_inter k₀.sub k₀.size).trans r)
  exact ⟨L,P,N,Q,Chain.leaf Q.small (Short.tiny Q y n j k n' g)⟩

end
end Tame.Subdivision

end
