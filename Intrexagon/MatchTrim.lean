module

public import Intrexagon.MatchChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T : Set Space} {a b u v t l r ε : ℝ}
  {X Y A B I O L P : Set Sphere} {M : Set R3} {d e : Plane → R3} {w g k : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {ρ : R3 → ℝ}

theorem Frame.trim (p : Frame K H S I O a b g h) (c : ∀ t, View.BoxAt K t)
    (n : ¬ Minor.HasCertificate K) (v : 0 < ε) (s : Short K a b ε) (l : Thin ε g) :
    Refine K (closure I) (g '' box) (arc K a b) (g '' axis) (surface S) h {closure I} ε := by
  obtain ⟨J,L,P,d,e,M,q,a₀,ρ,r,D,b₀⟩ := p.slim c v s l
  let k := g ∘ shrink ρ
  have i := D.model p.model
  obtain ⟨F,u⟩ := D.between p.model
  have common (x) (j : x ∈ surface S) : x ∈ caps J d e ↔ h x ∈ k '' cube := by
    rw [← p.decode j]
    exact (p.reads.inj.mem_image_iff q.on_surface j).symm.trans
      (D.surface p.model (p.reads.maps j)).symm
  obtain ⟨R,s₀,solid⟩ := q.solid
  obtain ⟨E,F',flat⟩ := q.affine solid
  obtain ⟨w,wind⟩ := q.winding solid
  obtain ⟨m,⟨disk⟩⟩ := flat.disk wind (flat.lining q solid) n
  obtain ⟨G,y,bg,z⟩ := q.prescribed solid flat disk u p.border common
  obtain ⟨j,w,t⟩ := fill_ball q.small i z
  let X := closure I \ L
  have xc : IsClosed X := isClosed_closure.sdiff q.small.split.left.opened
  have xo : surface S ⊆ X :=
    fun _ m => ⟨p.cell.split.left.limit m,fun a => disjoint_left.mp p.cell.split.miss (q.sub a) m⟩
  have xx : X ∪ closure L = closure I := by
    refine Subset.antisymm (union_subset sdiff_subset (closure_mono q.sub)) ?_
    exact fun _ m => or_iff_not_imp_right.mpr fun h => ⟨m,fun k => h (subset_closure k)⟩
  have xy : X ∩ closure L = surface (reduced J d e M) := by
    refine Subset.antisymm (fun _ m => (q.small.split.left.edge.subset m.2).resolve_left m.1.2) ?_
    exact fun _ m => ⟨⟨closure_mono q.sub (q.small.split.left.limit m),
      disjoint_right.mp q.small.split.miss m⟩,q.small.split.left.limit m⟩
  obtain ⟨B,A,o,h'⟩ := y.glue w xc isClosed_closure (xy.symm ▸ t.symm)
    (by rw [D.meet p.model,xy,z.image])
  have keep : EqOn B h (surface S) := (o.mono xo).trans bg
  have border := z.congr (t.symm.trans (h'.mono q.small.split.left.limit).symm)
  change Fit B (X ∪ closure L) (trace ρ g ∪ k '' box) at A
  have c' : trace ρ g ∪ k '' box = g '' box := D.cover g
  rw [xx,c'] at A
  have eq (x) : k (ax x) = g (ax x) := congrArg g (D.axis_eq x)
  have newF : Frame K J (reduced J d e M) L P a b k B :=
    ⟨q.small,i,w.congr h'.symm,border,(keep p.cell.first).trans (p.left.trans (eq _).symm),
      (keep p.cell.last).trans (p.right.trans (eq _).symm)⟩
  have step : k '' axis = g '' axis := by
    rw [axis,image_image,image_image]
    exact image_congr fun x _ => eq x
  have joined := (Assembly.frozen (K:=K) xc (y.congr o.symm)).join (Assembly.active newF)
    (by rw [xx,c']; exact A) (fun _ m => ⟨m.1,xy.subset m⟩) (xo.trans subset_union_left)
  rw [xx,c',empty_union,empty_union,step] at joined
  apply refine_one p.total joined keep
  rintro U (m|m)
  · exact Fine.points B X v U m
  rw [mem_singleton_iff] at m
  subst U
  rw [newF.total.image]
  exact ⟨a₀,b₀⟩

end
end Tame.Matching

end
