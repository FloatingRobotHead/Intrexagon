module

public import SweepTripleExtract

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

def unitAxis (U : Space) := ‖U‖⁻¹ • U

theorem axis_const {X : ℕ → Space} {U : Space} {a : ℝ}
    (hu : U ≠ 0) (ha : 0 < a) (cx : Tendsto X atTop (𝓝 (a • U)))
    (line : ∀ᶠ i in atTop, X i ∈ Submodule.span ℝ {U}) :
    ∀ᶠ i in atTop, unitAxis (X i) = unitAxis U := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hu
  have cl : Tendsto (fun i => l (X i)) atTop (𝓝 a) := by
    simpa only [map_smul,smul_eq_mul,hl,mul_one] using!
      (l.continuous_of_finiteDimensional.tendsto _).comp cx
  filter_upwards [line,cl.eventually_const_lt ha] with i hi pos
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hi
  have pr : 0 < r := by simpa only [← hr,map_smul,smul_eq_mul,hl,mul_one] using pos
  unfold unitAxis
  rw [← hr,norm_smul_of_nonneg pr.le,smul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ pr.ne',mul_one]

variable {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple} {P : Space}

theorem Limit.axis_const (s : Limit p b μ z) (fixed : ∀ i, (z i).P = P)
    (line : ∀ᶠ i in atTop, P - (z (s.φ i)).A ∈
      Submodule.span ℝ {longitudinal s.A s.W s.Z p}) :
    ∀ᶠ i in atTop, unitAxis (P - (z (s.φ i)).A) = unitAxis (longitudinal s.A s.W s.Z p) := by
  have ct := s.tracks.first_hit.sub s.ca
  simp only [fixed,add_sub_cancel_left] at ct
  exact Sweep.axis_const s.nonzero (zero_lt_one.trans s.order.1) ct line

end
end Tame.Ray.Box.ScaleArray.Sweep

end
