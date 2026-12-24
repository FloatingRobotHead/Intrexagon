module

public import LineFreedom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

structure Lateral where
  F : Space →ₗ[ℝ] ℝ
  d : ℝ
  zero : ∀ y ∈ through K c.l, F y = d
  exact_on : ∀ y ∈ A.P, F y = d → y ∈ through K c.l
  nontrivial : ∃ y ∈ A.P, F y ≠ d
  vanishes : ∀ j, F (K.curve (c.t j)) = d

theorem lateral (exc : c.freeLine) : Nonempty c.Lateral := by
  obtain ⟨i,j,ne,ai,aj⟩ := exc.2.1
  have on (v) : vertices K 0 c.x v ∈ A.P := by rw [c.frame_points]; exact c.on_plane _
  let X := vertices K 0 c.x i
  let Y := vertices K 0 c.x j
  have axis : axisLine X (Y-X) = through K c.l :=
    chord_line (A := K.curve c.l.1) (V := c.l.2) ai.1 aj.1 ne
  obtain ⟨F,h,⟨C,hC,nC⟩,ker⟩ := E.lateral (on i) (E.diff (on i) (on j)) (sub_ne_zero.mpr ne.symm)
  have zero (y) (hy : y ∈ through K c.l) : F y = F X := by
    rw [← axis] at hy
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (show y-X ∈ Submodule.span ℝ {Y-X} from hy)
    rw [← sub_eq_zero,← map_sub,← hr,map_smul,h,smul_zero]
  have exact_on (y) (hy : y ∈ A.P) (h : F y = F X) : y ∈ through K c.l := by
    rw [← axis]
    apply ker _ (E.diff (on i) hy)
    rw [map_sub,h,sub_self]
  have nc : F C ≠ F X := fun e => nC (by rw [map_sub,e,sub_self])
  have h0 := zero _ exc.1.1
  have h3 : F (K.curve (c.t 3)) = F X := zero _ ((c.frame_points 2) ▸ c.W)
  have h4 : F (K.curve (c.t 4)) = F X := zero _ ((c.frame_points 3) ▸ c.Z)
  refine ⟨⟨F,F X,zero,exact_on,⟨C,hC,nc⟩,?_⟩⟩
  intro j
  fin_cases j
  · exact h0
  · change F (K.curve (c.t 1)) = _
    rw [c.collapse,h0]
  · change F (K.curve (c.t 2)) = _
    rw [c.red]
    simp only [map_add,map_sub,map_smul,smul_eq_mul,h0,h3,h4]
    ring
  · exact h3
  · exact h4
  · change F (K.curve (c.t 5)) = _
    rw [c.blue]
    simp only [map_add,map_sub,map_smul,smul_eq_mul,h0,h3,h4]
    ring

end
end Tame.Ray.Box.ScaleArray.Cluster

end
