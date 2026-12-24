module

public import Intrexagon.MatchCone

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u t l r : ℝ} {X A B I O : Set Sphere}
  {w g : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3} {z : Plane}

abbrev Model (g : R3 → Sphere) := Fit g box (g '' box)
abbrev arc (K : Knot) (a b : ℝ) := onK K '' Icc a b

structure Frame (K : Knot) (H : Space ≃ₜ R3) (S : Set Space)
    (I O : Set Sphere) (a b : ℝ) (g : R3 → Sphere) (h : Sphere → Sphere) : Prop where
  cell : Cell K H S I O a b
  model : Model g
  total : Fit h (closure I) (g '' box)
  border : Fit h (surface S) (g '' cube)
  left : h (onK K a) = g (ax (-1))
  right : h (onK K b) = g (ax 1)

theorem model_comp {p : R3 → R3} (i : Model g) (c : ContinuousOn p box)
    (j : InjOn p box) (m : MapsTo p box box) : Model (g ∘ p) :=
  Fit.inclusion (i.cont.comp c m) (i.inj.comp j m)

theorem on_boundary (m : Model g) : Fit g cube (g '' cube) := m.restrict cube_box

theorem change_model (p : Fit w cube X) (q : Model g) (b : Fit h X (g '' cube)) :
    ∃ G : R3 → Sphere, Fit G box (g '' box) ∧
      (∀ y ∈ cube, G y = h (w y)) ∧
      ((∀ y ∈ ({ax (-1),ax 1} : Set R3), h (w y) = g y) → ∀ t, G (ax t) = g (ax t)) := by
  let F := invFunOn g cube ∘ h ∘ w
  have u : Fit F cube cube :=
    ((on_boundary q).inverse cube_compact).comp (b.comp p)
  have eq (x) (i : x ∈ cube) : g (F x) = h (w x) := (on_boundary q).right (b.maps (p.maps i))
  refine ⟨g ∘ Poly.extend F,q.comp (Cone.whole u),fun y i => ?_,fun z t => ?_⟩
  · rw [comp_apply,Cone.edge _ i,eq _ i]
  have a : F (ax (-1)) = ax (-1) := (on_boundary q).inj (u.maps minus) minus
    ((eq _ minus).trans (z _ (by simp)))
  have c : F (ax 1) = ax 1 := (on_boundary q).inj (u.maps plus) plus
    ((eq _ plus).trans (z _ (by simp)))
  rw [comp_apply,Cone.axial a c]

theorem fill_ball (p : Cell K H S I O a b) (q : Model g) (u : Fit h (surface S) (g '' cube)) :
    ∃ j, Fit j (closure I) (g '' box) ∧ EqOn j h (surface S) := by
  obtain ⟨w,i,t,_⟩ := p.standard.chart p.split
  obtain ⟨G,A,B,_⟩ := change_model t q u
  refine ⟨G ∘ invFunOn w box,A.comp (i.inverse box_compact),?_⟩
  intro x m
  obtain ⟨y,n,rfl⟩ := t.onto m
  rw [comp_apply,i.left (cube_box n),B _ n]

end
end Tame.Matching

end
