module

public import SweepTripleAxes
public import Mathlib.Data.Fintype.Prod

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology Set
noncomputable section

abbrev SideIndex := Fin 3 × Bool

def along (D : Space) : Space →ₗ[ℝ] ℝ := by
  classical
  exact if h : D ≠ 0 then Classical.choose (Module.Projective.exists_dual_eq_one ℝ h) else 0

theorem along_one {D : Space} (h : D ≠ 0) : along D D = 1 := by
  rw [along,dif_pos h]
  exact Classical.choose_spec (Module.Projective.exists_dual_eq_one ℝ h)

theorem along_axis {U : Space} (h : U ≠ 0) : along (unitAxis U) U = ‖U‖ := by
  have pos := norm_pos_iff.mpr h
  have e : unitAxis U ≠ 0 := smul_ne_zero (inv_pos.mpr pos).ne' h
  have he : ‖U‖ • unitAxis U = U := by rw [unitAxis,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  calc
    _ = along (unitAxis U) (‖U‖ • unitAxis U) := by rw [he]
    _ = _ := by rw [map_smul,along_one e,smul_eq_mul,mul_one]

def across (D : Space) (j : SideIndex) : Space →ₗ[ℝ] ℝ :=
  let f := EuclideanSpace.projₗ j.1 - (D j.1) • along D
  if j.2 then f else -f

theorem across_axis {U : Space} (h : U ≠ 0) (j : SideIndex) : across (unitAxis U) j U = 0 := by
  obtain ⟨i,b⟩ := j
  have pos := norm_pos_iff.mpr h
  have eq : (unitAxis U) i * ‖U‖ = U i := by
    change (‖U‖⁻¹ * U i) * ‖U‖ = _
    field_simp
  cases b <;> simp [across,along_axis h,eq,EuclideanSpace.projₗ]

theorem transverse_positive {U T : Space} (off : T ∉ Submodule.span ℝ {U}) :
    ∃ j : SideIndex, 0 < across (unitAxis U) j T := by
  by_contra! bad
  apply off
  let D := unitAxis U
  have eq : T = (along D T) • D := by
    ext i
    have p := bad (i,true)
    have n := bad (i,false)
    change T i - D i * along D T ≤ 0 at p
    change -(T i - D i * along D T) ≤ 0 at n
    change T i = along D T * D i
    linarith
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)))

end
end Tame.Ray.Box.ScaleArray.Sweep

end
