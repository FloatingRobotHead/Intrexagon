module

public import Intrexagon.MatchHalves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {H : Space ≃ₜ R3} {a b u v t r : ℝ} {L P : Set Sphere} {d e f : Plane → R3}
  {w g k : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {d' e' : Plane → R3}

structure Centered (d : Plane → R3) (x : R3) (d' : Plane → R3) : Prop where
  disk : Disk d'
  panel_eq : panel d' = panel d
  face_eq : face d' = face d
  same : EqOn d' d Poly.edge
  center : d' 0 = x

theorem center (p : Disk d) (m : x ∈ face d) : ∃ d', Centered d x d' := by
  obtain ⟨u,n,rfl⟩ := m
  obtain ⟨F,h,j⟩ := Square.move n
  have eq : F 0 = u := by simpa using j.eq_of_nhds
  have im : F '' Poly.inner = Poly.inner := Subset.antisymm
    (image_subset_iff.mpr fun _ m => h.preserve m)
    (fun _ m => ⟨_,h.symm.preserve m,F.apply_symm_apply _⟩)
  exact ⟨d ∘ F,
    ⟨p.cont.comp F.continuous.continuousOn h.slab,p.inj.comp F.injective.injOn h.slab,
     p.pl.comp (h.pl.mono (subset_univ _)) h.slab⟩,
    by rw [panel,panel,image_comp,h.fit.image],
    by rw [face,face,image_comp,im],
    fun x i => congrArg d (h.rim i),congrArg d eq⟩

theorem Centered.pair (p : Pair d e) (s : Centered d x d') (t : Centered e y e') : Pair d' e' :=
  ⟨s.disk,t.disk,s.same.trans (p.eq.trans t.same.symm),
    (show Disjoint (face d') (face e') by rw [s.face_eq,t.face_eq]; exact p.dis)⟩

structure Half (H : Space ≃ₜ R3) (d f : Plane → R3) (L : Set Sphere)
    (w : R3 → Sphere) : Prop where
  total : Fit w box (closure L)
  border : Fit w cube (pane H f ∪ pane H d)
  lid : ∀ z ∈ slab, w (1,z) = place H (f z)
  back : ∀ z ∈ slab, w (Square.rest z) = place H (d z)

theorem half_chart (p : Pair f d) (s : Split (pane H f ∪ pane H d) L P) :
    ∃ w, Half H d f L w := by
  obtain ⟨g,a,b⟩ := Square.cylinder.toPair.map_on p
  obtain ⟨c,h,i,n⟩ := Square.cylinder.toPair.transport p a b
  rw [← Square.cylinder.union] at c h i n
  have v : Param g (panel f ∪ panel d) := ⟨c,i,h,n⟩
  have m : place H '' (panel f ∪ panel d) = pane H f ∪ pane H d := image_union _ _ _
  obtain ⟨w,t,u⟩ := fill v (show Split (place H '' (panel f ∪ panel d)) L P by rwa [m])
  have e : w '' cube = pane H f ∪ pane H d := by rw [u.image_eq,image_comp,n,m]
  have w' : Fit w cube (pane H f ∪ pane H d) := e ▸ t.full.restrict cube_box
  exact ⟨w,t.full,w',fun z r => (u (top_mem r)).trans (congrArg _ (a _ r)),
    fun z r => (u (Square.cylinder.right (mem_image_of_mem _ r))).trans (congrArg _ (b _ r))⟩

theorem Half.low (p : Half H d f L w) : w (ax (-1)) = place H (d 0) := by
  have a := p.back 0 (inner_slab zero_inner)
  have k := Square.rest_half (inner_slab zero_inner)
  simp only [Square.half,smul_zero] at k
  rw [k] at a
  exact a

theorem Half.high (p : Half H d f L w) : w (ax 1) = place H (f 0) :=
  p.lid 0 (inner_slab zero_inner)

end
end Tame.Matching

end
