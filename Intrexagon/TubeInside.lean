module

public import Intrexagon.TubeRim

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b v t l r : ℝ} {I O L P : Set Sphere}
  {M N : Set R3} {d e : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane} {R : Domain → Sphere}
variable {X : Set R3} {p : Domain}

abbrev ends (H : Space ≃ₜ R3) (d e : Plane → R3) :=
  place H '' face d ∪ place H '' face e

theorem Trim.east_wall (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    (R ∘ east) '' flank = surface (reduced H d e M) \ ends H d e :=
  c.parts.first.rim q.small.split c.parts.sign (fun _ h => (c.parts.start _ h).1)
    (fun _ h => (c.parts.finish _ h).1)

theorem Trim.west_wall (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    (R ∘ west) '' flank = surface S \ ends H d e :=
  c.parts.second.rim q.old.split.swap c.parts.sign (fun _ h => (c.parts.start _ h).2)
    (fun _ h => (c.parts.finish _ h).2)

theorem Trim.touch (q : Trim K H S I O L P a b d e M) {x : Sphere} (h : x ∈ ends H d e) :
    x ∈ surface S ∩ surface (reduced H d e M) ∧ closure L ∪ closure O ∈ 𝓝 x := by
  obtain ⟨N,p,_⟩ := q.outer
  have t : x ∈ pane H d ∪ pane H e := h.imp (fun i => image_mono (face_sub _) i)
    (fun i => image_mono (face_sub _) i)
  have m := q.on_surface t
  have n := (q.rim.symm.subset t).1
  have v : ∀ᶠ y in 𝓝 x, y ∈ surface S ↔ y ∈ surface (reduced H d e M) := by
    rw [← place_image H,reduced,placed]
    have j {x : R3} (w : SameAt (H '' S) (shell d e M) x) :
        ∀ᶠ y in 𝓝 (place H x), y ∈ place H '' (H '' S) ↔ y ∈ place H '' shell d e M := by
      filter_upwards [(place_open H).isOpenMap.image_mem_nhds
        (show {y | y ∈ H '' S ↔ y ∈ shell d e M} ∈ 𝓝 x from w)] with y l
      obtain ⟨z,r,rfl⟩ := l
      rwa [(place_inj H).mem_set_image,(place_inj H).mem_set_image]
    rcases h with ⟨z,k,rfl⟩|⟨z,k,rfl⟩
    · exact j ((p.at_mark k).trans (q.cut.new.at_mark k).symm)
    exact j ((p.swap.at_mark k).trans (q.cut.new.swap.at_mark k).symm)
  refine ⟨⟨m,n⟩,?_⟩
  filter_upwards [q.old.split.germ q.small.split q.guard m v] with y i
  by_cases t : y ∈ I
  · exact Or.inl (subset_closure (i t))
  exact Or.inr (q.old.split.swap.opposite.symm.subset t)

theorem Trim.wall (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    R '' skin = (surface (reduced H d e M) ∪ surface S) \ ends H d e := by
  rw [sides,image_union,← image_comp,← image_comp,q.east_wall c,q.west_wall c,union_sdiff_distrib]

theorem image_inner {X : Type} {F : Domain → X} (p : InjOn F Tube) :
    F '' OpenTube = F '' Tube \ F '' skin := by
  have r : Tube \ skin = OpenTube := by
    ext x; exact (lt_iff_le_and_ne (a := ‖x.2‖) (b := 1)).symm
  rw [← r,p.image_sdiff,inter_eq_self_of_subset_right skin_tube]

theorem Trim.opened (q : Trim K H S I O L P a b d e M) (c : Solid H R L O d e s) :
    IsOpen (R '' OpenTube) := by
  rw [image_inner c.fit.inj,c.fit.image]
  have t := (skin_compact.image_of_continuousOn (c.fit.cont.mono skin_tube)).isClosed
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨m,n⟩
  apply inter_mem _ (t.isOpen_compl.mem_nhds n)
  by_cases v : x ∈ ends H d e
  · exact (q.touch v).2
  rw [q.wall c] at n
  rcases m with a|a
  · have k := (q.small.split.left.edge.subset a).resolve_right (fun t => n ⟨Or.inl t,v⟩)
    exact mem_of_superset (q.small.split.left.opened.mem_nhds k) (subset_closure.trans subset_union_left)
  have k := (q.old.split.right.edge.subset a).resolve_right (fun t => n ⟨Or.inr t,v⟩)
  exact mem_of_superset (q.old.split.right.opened.mem_nhds k) (subset_closure.trans subset_union_right)

end
end Tame.Subdivision

end
