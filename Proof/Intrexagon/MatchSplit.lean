module

public import Intrexagon.MatchDivide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T : Set Space} {a b u v t l r : ℝ}
  {Y A I O L R P Q : Set Sphere} {d e : Plane → R3} {w g k : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
variable {S₁ S₂ : Set Space} {g₁ g₂ : R3 → Sphere}

theorem transfer {V : Set R3} {α : R3 → R3}
    (p : Fit h (closure I) Y) (z : Fit w box (closure I))
    (l : Fit (w ∘ α) V A) (m : MapsTo α V box)
    (e : EqOn (h ∘ w) g box) :
    Fit h A ((g ∘ α) '' V) := by
  have i : A ⊆ closure I := by
    rw [← l.image]
    exact image_subset_iff.mpr fun _ u => z.maps (m u)
  have q : h '' A = (g ∘ α) '' V := by
    rw [← l.image,image_image]
    exact image_congr fun _ u => e (m u)
  exact q ▸ p.restrict i

theorem per_cell {α : R3 → R3}
    (p : Cell K J T L P u v) (i : Fit h (closure I) Y) (z : Fit w box (closure I))
    (e : EqOn (h ∘ w) g box) (q : Model g)
    (c : Continuous α) (d : Injective α) (m : MapsTo α box box)
    (a : Fit (w ∘ α) box (closure L)) (b : Fit (w ∘ α) cube (surface T))
    (l : w (α (ax (-1))) = onK K u) (r : w (α (ax 1)) = onK K v) :
    Frame K J T L P u v (g ∘ α) h := by
  refine ⟨p,model_comp q c.continuousOn d.injOn m,transfer i z a m e,
    transfer i z b (m.mono_left cube_box) e,?_,?_⟩
  · rw [← l]
    exact e (m (cube_box minus))
  rw [← r]
  exact e (m (cube_box plus))

theorem Division.frames (D : Division K J S S₁ S₂ I L R P Q a t b w) (p : Frame K H S I O a b g h) :
    ∃ G j, Frame K J S₁ L P a t (G ∘ lo) j ∧ Frame K J S₂ R Q t b (G ∘ hi ∘ rev) j ∧
      Fit j (closure I) (g '' box) ∧ EqOn j h (surface S) ∧ ∀ x, G (ax x) = g (ax x) := by
  have z := D.aligned
  obtain ⟨G,j,r,m⟩ := change_model z.border p.model p.border
  have v := m (by
    rintro _ (rfl|e)
    · rw [z.start,p.left]
    rw [mem_singleton_iff] at e
    rw [e,z.finish,p.right])
  let H' := G ∘ invFunOn w box
  have u : Fit H' (closure I) (g '' box) := j.comp (z.full.inverse box_compact)
  have k : EqOn (H' ∘ w) G box := fun _ i => congrArg G (z.full.left i)
  have l : Model G := Fit.inclusion j.cont j.inj
  have a₁ := per_cell D.left u z.full k l lo_cont lo_inj lo_box z.low z.low_side
    (by rw [show lo (ax (-1)) = ax (-1) by norm_num [lo,ax],z.start])
    (by rw [show lo (ax 1) = ax 0 by norm_num [lo,ax],z.middle])
  have a₂ := per_cell (α:=hi ∘ rev) D.right u z.full k l (hi_cont.comp rev_cont)
    (hi_inj.comp (show Involutive rev from rev_rev).injective) (hi_box.comp rev_box.maps)
    (z.high.comp rev_box) (z.high_side.comp rev_cube)
    (by rw [show (hi ∘ rev) (ax (-1)) = ax 0 by norm_num [hi,rev,ax],z.middle])
    (by rw [show (hi ∘ rev) (ax 1) = ax 1 by norm_num [hi,rev,ax],z.finish])
  refine ⟨G,H',a₁,a₂,u,?_,v⟩
  intro x i
  obtain ⟨y,n,rfl⟩ := z.border.onto i
  exact (k (cube_box n)).trans (r _ n)

end
end Tame.Matching

end
