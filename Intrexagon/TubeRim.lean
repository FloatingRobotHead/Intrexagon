module

public import Intrexagon.TurnoverMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {H : Space ≃ₜ R3} {a b u t l : ℝ} {A L P : Set Sphere} {d e g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane}
variable {p : Domain}

abbrev skin := {p : Domain | ‖p.2‖ = 1}
abbrev flank := {x : R3 | x ∈ box ∧ ‖x.2‖ = 1}

theorem skin_compact : IsCompact skin := compact_tube.of_isClosed_subset
  (isClosed_eq continuous_snd.norm continuous_const) (fun _ m => le_of_eq m)

theorem skin_tube : skin ⊆ Tube := fun _ m => le_of_eq m
theorem open_tube : OpenTube ⊆ Tube := fun p m => (show ‖p.2‖ < 1 from m).le
theorem flank_cube : flank ⊆ cube := by
  rintro x ⟨m,e⟩
  exact cube_iff.mpr (le_antisymm (by simpa using m)
    (e.symm.trans_le (norm_snd_le x)))

theorem sides : skin = east '' flank ∪ west '' flank := by
  refine Subset.antisymm ?_ (union_subset
    (image_subset_iff.mpr fun _ h => h.2) (image_subset_iff.mpr fun _ h => h.2))
  intro p k
  rcases halves p (skin_tube k) with ⟨x,m,rfl⟩|⟨x,m,rfl⟩
  · exact Or.inl ⟨x,⟨m,k⟩,rfl⟩
  exact Or.inr ⟨x,⟨m,k⟩,rfl⟩

theorem Fill.image_cube (t : Split A L P) (q : Fill H F L) : F '' cube = A := by
  have j : box \ Banks.core = cube := by
    ext x; simp [box,Banks.core,cube,le_antisymm_iff]
  have g : closure L \ L = A := by
    rw [t.left.edge,union_sdiff_left,sdiff_eq_self_iff_disjoint.mpr t.miss]
  rw [← j,← g,← q.full.image,← q.inside.image]
  rw [q.full.inj.image_sdiff,inter_eq_self_of_subset_right ball_subset_closedBall]

theorem Fill.rim (t : Split A L P) (q : Fill H F L) (n : |s| = 1)
    (a : ∀ z ∈ slab, F (1,z) = place H (d z)) (b : ∀ z ∈ slab, F (-1,z) = place H (e (mirror s z))) :
    F '' flank = A \ (place H '' face d ∪ place H '' face e) := by
  rw [← q.image_cube t]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,i,rfl⟩
    refine ⟨mem_image_of_mem _ (flank_cube i),?_⟩
    rintro (⟨_,⟨y,h,rfl⟩,j⟩|⟨_,⟨y,h,rfl⟩,j⟩)
    · have t := q.full.inj (cube_box (top_mem (inner_slab h))) i.1 ((a _ (inner_slab h)).trans j)
      exact (inner_iff.mp h).ne (show ‖((1,y):R3).2‖ = 1 by rw [t]; exact i.2)
    have l : mirror s y ∈ slab := (mirror_norm n _).trans_le (inner_slab h)
    have t := q.full.inj (cube_box (bottom_mem l)) i.1 (by rw [b _ l,mirror_eq n]; exact j)
    have u := i.2
    rw [← t,mirror_norm n] at u
    exact (inner_iff.mp h).ne u
  rintro _ ⟨⟨x,m,rfl⟩,j⟩
  have h := cube_box m
  refine ⟨x,⟨h,?_⟩,rfl⟩
  by_contra n'
  have w := (box_iff.mp h).2
  have u : ‖x.2‖ < 1 := lt_of_le_of_ne w n'
  have first : |x.1| = 1 := by
    have e := cube_iff.mp m
    rw [Prod.norm_def,Real.norm_eq_abs] at e
    exact ((max_choice _ _).resolve_right (fun k => u.ne (k.symm.trans e))).symm.trans e
  apply j
  rcases (abs_eq one_pos.le).mp first with z|z
  · exact Or.inl ⟨_,⟨_,inner_iff.mpr u,rfl⟩,(a _ w).symm.trans (congrArg F (Prod.ext z.symm rfl))⟩
  exact Or.inr ⟨_,⟨_,inner_iff.mpr ((mirror_norm n _).trans_lt u),rfl⟩,
    (b _ w).symm.trans (congrArg F (Prod.ext z.symm rfl))⟩

end
end Tame.Subdivision

end
