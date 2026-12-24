module

public import Intrexagon.SlopeCut

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F G : Domain → R3} {x y : R3} {u v z : Plane} {s t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}
variable {f g : R3 → R3}
variable {A B P Q : Set World}

theorem glue_blocks {H J : R3 → World} (p : Block (firstBand F m) d e H A)
    (q : Block (secondBand F m) d e J B) (t : closure A ∩ closure B = up (lids d e)) :
    ∃ G, Fit G Tube (closure A ∪ closure B) ∧ EqOn G (OnePoint.some ∘ exchange F m) skin := by
  have k := isCompact_closedBall (0:R3) 1
  let f := H ∘ invFunOn east box
  let g := J ∘ invFunOn west box
  have a : Fit f (east '' box) (closure A) := p.fit.comp (east_fit.inverse k)
  have b : Fit g (west '' box) (closure B) := q.fit.comp (west_fit.inverse k)
  have ef (x) (n : x ∈ box) : f (east x) = H x := congrArg H (east_fit.left n)
  have eg (x) (n : x ∈ box) : g (west x) = J x := congrArg J (west_fit.left n)
  have h : EqOn f g ((east '' box) ∩ (west '' box)) := by
    rintro _ ⟨⟨x,i,rfl⟩,y,l,s⟩
    obtain ⟨rfl,v⟩ := ends_only i l s.symm
    rw [ef x i,← s,eg x i]
    obtain ⟨z,r,rfl|rfl⟩ := box_ends i v
    · rw [p.top _ r,q.top _ r]
    rw [p.bottom _ r,q.bottom _ r]
  have j : closure A ∩ closure B ⊆ f '' ((east '' box) ∩ (west '' box)) := by
    rw [t]
    have end_pt {x : R3} (u : x ∈ cube) (l : |x.1| = 1) :
        east x ∈ (east '' box) ∩ (west '' box) :=
      ⟨mem_image_of_mem _ (cube_box u),⟨x,cube_box u,(shared l x.2).symm⟩⟩
    rintro _ ⟨_,(⟨z,w,rfl⟩|⟨z,w,rfl⟩),rfl⟩
    · exact ⟨_,end_pt (top_mem w) abs_one,(ef _ (cube_box (top_mem w))).trans (p.top _ w)⟩
    exact ⟨_,end_pt (bottom_mem w) (by norm_num),(ef _ (cube_box (bottom_mem w))).trans (p.bottom _ w)⟩
  obtain ⟨G,w,u,v⟩ := a.glue b (k.image east_cont).isClosed (k.image west_cont).isClosed h j
  rw [← tube_eq] at w
  refine ⟨G,w,?_⟩
  rw [sides]
  rintro _ (⟨x,i,rfl⟩|⟨x,i,rfl⟩)
  · exact (u (mem_image_of_mem _ i.1)).trans ((ef x i.1).trans (p.side i))
  exact (v (mem_image_of_mem _ i.1)).trans ((eg x i.1).trans (q.side i))

theorem Parallel.exterior (j : Parallel F m d e) :
    ∃ G, Fit G Tube (inside F)ᶜ ∧ EqOn G (OnePoint.some ∘ exchange F m) skin := by
  obtain ⟨A,B,P,Q,c⟩ := j.cut
  obtain ⟨H,p⟩ := j.first_caps.block c.left
  obtain ⟨J,q⟩ := j.second_caps.block c.right
  obtain ⟨G,w,u⟩ := glue_blocks p q c.meet
  rw [c.cover,c.old.opposite] at w
  exact ⟨G,w,u⟩

theorem Lining.exterior (t : Lining F) (D : SlopeSquare F m) :
    ∃ G, Fit G Tube (inside F)ᶜ ∧ ∀ s u, G (s,rim u) = ↑(F (u,rim (s + m • u))) := by
  obtain ⟨e,j,q⟩ := (slope_disk D).parallel t
  obtain ⟨G,w,h⟩ := (Parallel.mk t (slope_disk D) j q).exterior
  exact ⟨G,w,fun s u => (h (show (s,rim u) ∈ skin from rim_norm _)).trans
    (congrArg OnePoint.some (exchange_rim _ _ _ _))⟩

end
end Tame.Subdivision

end
