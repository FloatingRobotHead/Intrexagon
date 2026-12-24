module

public import Intrexagon.MatchCentered

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {A B I L R : Set Sphere} {d e f : Plane → R3} {w k : R3 → Sphere} {h j : Sphere → Sphere}
  {x y : R3} {z : Plane}
open Tame.Cut
variable {w₁ w₂ : R3 → Sphere}

theorem common_map (p : Half H d f L w₁) (q : Half H e f R w₂)
    (m : closure L ∩ closure R = pane H f) (n : closure L ∪ closure R = closure I) :
    ∃ w, Fit w box (closure I) ∧ EqOn (w ∘ lo) w₁ box ∧ EqOn (w ∘ hi) w₂ box := by
  let u := w₁ ∘ invFunOn lo box
  let v := w₂ ∘ invFunOn hi box
  have a : Fit u (lo '' box) (closure L) := p.total.comp (lo_fit.inverse box_compact)
  have b : Fit v (hi '' box) (closure R) := q.total.comp (hi_fit.inverse box_compact)
  have c {x} (i : x ∈ box) : u (lo x) = w₁ x := congrArg w₁ (lo_fit.left i)
  have l {x} (i : x ∈ box) : v (hi x) = w₂ x := congrArg w₂ (hi_fit.left i)
  have r : EqOn u v ((lo '' box) ∩ (hi '' box)) := by
    rintro _ ⟨⟨x,i,rfl⟩,y,j,h⟩
    obtain ⟨rfl,z,k,rfl⟩ := overlap_box i j h.symm
    exact (c i).trans ((p.lid _ k).trans ((q.lid _ k).symm.trans
      ((l i).symm.trans (congrArg v h))))
  have s : closure L ∩ closure R ⊆ u '' ((lo '' box) ∩ (hi '' box)) := by
    rw [m]
    rintro _ ⟨_,⟨z,i,rfl⟩,rfl⟩
    have h := cube_box (top_mem i)
    exact ⟨_,⟨mem_image_of_mem _ h,⟨_,h,rfl⟩⟩,(c h).trans (p.lid _ i)⟩
  obtain ⟨w,h,x,y⟩ := a.glue b (box_compact.image lo_cont).isClosed
    (box_compact.image hi_cont).isClosed r s
  rw [cover_box,n] at h
  exact ⟨w,h,fun _ i => (x (mem_image_of_mem _ i)).trans (c i),
    fun _ i => (y (mem_image_of_mem _ i)).trans (l i)⟩

theorem common_border (p : Half H d f L w₁) (q : Half H e f R w₂)
    (m : EqOn (w ∘ lo) w₁ box) (n : EqOn (w ∘ hi) w₂ box) :
    w '' cube = pane H d ∪ pane H e := by
  have low (z) (i : z ∈ slab) : w (down z) = place H (d z) := by
    rw [← lo_rest]
    exact (m (cube_box (Square.cylinder.right (mem_image_of_mem _ i)))).trans (p.back z i)
  have high (z) (i : z ∈ slab) : w (Poly.up z) = place H (e z) := by
    rw [← hi_rest]
    exact (n (cube_box (Square.cylinder.right (mem_image_of_mem _ i)))).trans (q.back z i)
  rw [cover_cube,image_union,union_comm,pane,pane,panel,panel,image_image,image_image,image_image,image_image]
  exact congrArg₂ (· ∪ ·) (image_congr low) (image_congr high)

structure Aligned (K : Knot) (S : Set Space) (I L R A B : Set Sphere) (a t b : ℝ)
    (w : R3 → Sphere) : Prop where
  full : Fit w box (closure I)
  border : Fit w cube (surface S)
  low : Fit (w ∘ lo) box (closure L)
  low_side : Fit (w ∘ lo) cube A
  high : Fit (w ∘ hi) box (closure R)
  high_side : Fit (w ∘ hi) cube B
  start : w (ax (-1)) = onK K a
  middle : w (ax 0) = onK K t
  finish : w (ax 1) = onK K b

theorem align (p : Half H d f L w₁) (q : Half H e f R w₂)
    (m : closure L ∩ closure R = pane H f) (n : closure L ∪ closure R = closure I)
    (s : pane H d ∪ pane H e = surface S)
    (a₀ : d 0 = H (K.curve a)) (t₀ : f 0 = H (K.curve t)) (b₀ : e 0 = H (K.curve b)) :
    ∃ w, Aligned K S I L R (pane H f ∪ pane H d) (pane H f ∪ pane H e) a t b w := by
  obtain ⟨w,h,u,v⟩ := common_map p q m n
  have l := (common_border p q u v).trans s
  refine ⟨w,h,l ▸ h.restrict cube_box,p.total.congr u.symm,
    p.border.congr (u.mono cube_box).symm,q.total.congr v.symm,
    q.border.congr (v.mono cube_box).symm,?_,?_,?_⟩
  · rw [← show lo (ax (-1)) = ax (-1) by norm_num [lo,ax]]
    exact (u (cube_box minus)).trans (p.low.trans (by rw [a₀,place_apply]))
  · rw [← show lo (ax 1) = ax 0 by norm_num [lo,ax]]
    exact (u (cube_box plus)).trans (p.high.trans (by rw [t₀,place_apply]))
  rw [← show hi (ax (-1)) = ax 1 by norm_num [hi,ax]]
  exact (v (cube_box minus)).trans (q.low.trans (by rw [b₀,place_apply]))

end
end Tame.Matching

end
