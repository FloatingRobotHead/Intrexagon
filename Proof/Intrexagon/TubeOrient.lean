module

public import Intrexagon.ArcTrim
public import Intrexagon.OrientationEnds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S T : Set Space} {a b u v t l r : ℝ}
  {I O L P : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {f g : R3 → R3} {x y : R3}
open Sides

theorem coincident {φ ψ : Sphere → ℝ} (m : x ∈ H '' S)
    (z : SameAt (H '' S) (H '' T) x)
    (p : Split (surface S) I O) (q : Split (surface T) L P) (u : O ⊆ P)
    (a : ∀ x, Signed (surface S) φ x) (b : ∀ x, Signed (surface T) ψ x)
    (c : ∀ x ∈ I, φ x = 1) (d : ∀ x ∈ O, φ x = -1)
    (e : ∀ x ∈ L, ψ x = 1) (f : ∀ x ∈ P, ψ x = -1) :
    φ ∘ place H =ᶠ[𝓝 x] ψ ∘ place H := by
  have l : place H x ∈ surface S := by rw [← place_image H]; exact mem_image_of_mem _ m
  have g : ∀ᶠ y in 𝓝 (place H x), y ∈ surface S ↔ y ∈ surface T := by
    filter_upwards [(place_open H).isOpenMap.image_mem_nhds
      (show {y | y ∈ H '' S ↔ y ∈ H '' T} ∈ 𝓝 x from z)] with w h
    obtain ⟨y,i,rfl⟩ := h
    rw [← place_image H,← place_image H T,(place_inj H).mem_set_image,(place_inj H).mem_set_image]
    exact i
  have j := (place_open H).continuous.tendsto x
  filter_upwards [j.eventually g,j.eventually (p.germ q u l g)] with y t h
  by_cases v : place H y ∈ surface S
  · exact ((a _).1 v).1.trans ((b _).1 (t.mp v)).1.symm
  rcases p.out v with w|w
  · exact (c _ w).trans (e _ (h w)).symm
  exact (d _ w).trans (f _ (u w)).symm

theorem Trim.params (q : Trim K H S I O L P a b d e M) :
    ∃ (s : ℝ) (f g : R3 → R3), |s| = 1 ∧ Param f (H '' S) ∧ Param g (shell d e M) ∧
      (∀ z ∈ slab, f (1,z) = d z ∧ g (1,z) = d z) ∧
      (∀ z ∈ slab, f (-1,z) = e (mirror s z) ∧ g (-1,z) = e (mirror s z)) := by
  obtain ⟨N,p,_⟩ := q.outer
  obtain ⟨φ,h,x,y⟩ := q.old.split.sign
  obtain ⟨ψ,h',x',y'⟩ := q.small.split.sign
  let T := reduced H d e M
  have j : H '' T = shell d e M := H.surjective.image_preimage _
  have c := q.cut.new
  rw [← j] at c ⊢
  have w : ∀ z, Signed (H '' S) (φ ∘ place H) z := by
    rw [← place_preimage H]
    exact open_sign (place_open H) h
  have v : ∀ z, Signed (H '' T) (ψ ∘ place H) z := by
    rw [← place_preimage H T]
    exact open_sign (place_open H) h'
  have t {u v : Plane → R3} (l : Capped (H '' S) N u v) (r : Capped (H '' T) M u v) :
      φ ∘ place H =ᶠ[𝓝 (u 0)] ψ ∘ place H := by
    have m : u 0 ∈ face u := mem_image_of_mem _ zero_inner
    exact coincident (l.sub (face_sub _ m)) ((l.at_mark m).trans (r.at_mark m).symm)
      q.old.split q.small.split q.guard h h' x y x' y'
  exact Orientation.ends p c w v (t p c) (t p.swap c.swap)

end
end Tame.Subdivision

end
