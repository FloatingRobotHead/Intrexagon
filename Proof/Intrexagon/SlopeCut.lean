module

public import Intrexagon.SlopeSpheres

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {E : Sphere ≃ₜ World} {F G : Domain → R3} {x y : R3} {u v z : Plane} {s t : T}
  {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}
variable {f g : R3 → R3}
variable {O A B P Q : Set World}

theorem Caps.split (p : Caps f d e) (s : IsPreconnected O)
    (n : Disjoint O (up (f '' flank ∪ lids d e))) :
    ∃ A B, Split (up (f '' flank) ∪ up (lids d e)) A B ∧ O ⊆ B := by
  obtain ⟨g,m,_⟩ := p
  have u := standard_round m.round
  obtain ⟨A,B,t⟩ := u.split
  rw [up,up,← image_union]
  rcases t.either s n with a|a
  · exact ⟨_,_,t.swap,a⟩
  exact ⟨_,_,t,a⟩

theorem Parallel.cut (j : Parallel F m d e) :
    ∃ A B P Q, Banks.Cut (up (front F m)) (up (rear F m)) (up (lids d e))
      (beyond F) (inside F) A P B Q := by
  have k := j.lining.compact_split
  have o := k.left.connected
  obtain ⟨A,P,a,h⟩ := j.first_caps.split o
    (disjoint_image_of_injective OnePoint.coe_injective (j.avoids front_skin))
  obtain ⟨B,Q,b,l⟩ := j.second_caps.split o
    (disjoint_image_of_injective OnePoint.coe_injective (j.avoids rear_skin))
  have v : IsCompact (front F m) := j.lining.firstBand_fit.compact flank_compact
  have w : IsCompact (rear F m) := j.lining.secondBand_fit.compact flank_compact
  have q := j.first.compact.union j.second.compact
  have x := j.lining.mid_exclusive m
  refine ⟨A,B,P,Q,(v.image OnePoint.continuous_coe).isClosed,(w.image OnePoint.continuous_coe).isClosed,
    (q.image OnePoint.continuous_coe).isClosed,?_,?_,?_,a,b,h,l,?_,?_⟩
  · rw [up,up,up,← image_inter OnePoint.coe_injective,← image_inter OnePoint.coe_injective,
      j.overlap front_skin inter_subset_left]
  · rw [up,up,up,← image_inter OnePoint.coe_injective,← image_inter OnePoint.coe_injective,
      j.overlap rear_skin inter_subset_right,inter_comm]
  · rw [up,up,← image_union,front_rear]
    exact k.swap
  · obtain ⟨y,m,n⟩ := x.1
    exact ⟨_,mem_image_of_mem _ m,fun b => n (OnePoint.coe_injective.mem_set_image.mp b)⟩
  obtain ⟨y,m,n⟩ := x.2
  exact ⟨_,mem_image_of_mem _ m,fun b => n (OnePoint.coe_injective.mem_set_image.mp b)⟩

structure Block (f : R3 → R3) (d e : Plane → R3) (G : R3 → World)
    (A : Set World) : Prop where
  fit : Fit G box (closure A)
  side : EqOn G (OnePoint.some ∘ f) flank
  top : ∀ z ∈ slab, G (1,z) = ↑(d z)
  bottom : ∀ z ∈ slab, G (-1,z) = ↑(e z)

theorem Caps.block (p : Caps f d e) (q : Split (up (f '' flank) ∪ up (lids d e)) A P) :
    ∃ G, Block f d e G A := by
  obtain ⟨g,r,b,i,l⟩ := p
  obtain ⟨E,a⟩ := r.ball
  have c (x) (m : x ∈ cube) : E.symm ↑x = ↑(g x) := E.symm_apply_eq.mpr (a _ m).symm
  have w : E.symm '' equator = up (f '' flank) ∪ up (lids d e) := by
    rw [up,up,← image_union,← r.eq,Banks.equator,rimAt,image_image,image_image]
    exact image_congr c
  obtain ⟨H,t,y⟩ := choose_inside E.symm (show Split (E.symm '' equator) A P by rwa [w])
  let G := H ∘ (OnePoint.some : R3 → World)
  have h : G '' box = closure A := by
    rw [← y,← H.image_closure,compact_ball _ zero_lt_one]
    exact image_comp _ _ _
  have v : Fit G box (closure A) := h ▸ Fit.inclusion
    (H.continuous.comp OnePoint.continuous_coe).continuousOn
    (H.injective.comp OnePoint.coe_injective).injOn
  have u (x) (m : x ∈ cube) : G x = ↑(g x) :=
    (t (mem_image_of_mem _ m)).trans (c x m)
  exact ⟨G,v,fun x m => (u x (flank_cube m)).trans (congrArg OnePoint.some (b m)),
    fun z m => (u _ (top_mem m)).trans (congrArg OnePoint.some (i _ m)),
    fun z m => (u _ (bottom_mem m)).trans (congrArg OnePoint.some (l _ m))⟩

end
end Tame.Subdivision

end
