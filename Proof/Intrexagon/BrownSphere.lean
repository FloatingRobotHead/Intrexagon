module

public import Intrexagon.BrownPolar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture

def mid : I := ⟨1/2,by constructor <;> norm_num⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {g : UnitShell V × I → X}

def Patch (g : UnitShell V × I → X) : Prop :=
  ∃ z ∈ middle (UnitShell V), ∃ E : X ≃ₜ OnePoint V, ∀ᶠ t in 𝓝 z, E (g t) = polar t

theorem polar_mid (x : UnitShell V) : polar (x,mid) = ↑x.val := by
  rw [polar_val (p := (x,mid)) (by norm_num [mid])]
  change (↑(radius (1/2) • x.val) : OnePoint V) = ↑x.val
  rw [show radius (1/2) = 1 by norm_num [radius,gap],one_smul]

theorem Collar.sphere (k : Collar g) (p : Patch g) (h : Heights X)
    (dim : 1 < Module.finrank ℝ V) :
    ∃ H : X ≃ₜ OnePoint V, ∀ x : UnitShell V, H (g (x,mid)) = ↑x.val := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  have rank : 1 < Module.rank ℝ V := by rw [← Module.finrank_eq_rank]; exact_mod_cast dim
  have : ConnectedSpace (UnitShell V) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere rank (0:V) zero_le_one)
  obtain ⟨F,d,e⟩ := k.quotient h polar_suspension
  obtain ⟨z,u,E,m⟩ := p
  have n : radius z.2.val • z.1.val ≠ (0:V) := norm_pos_iff.mp (by
    rw [radius_norm _ u.1.le u.2]; exact div_pos u.1 (gap_pos u.2))
  have t := k.patch e u E m
  rw [polar_val u.2] at t
  obtain ⟨H,l⟩ := d.matching dim E n t
  exact ⟨H,fun x => l _ _ (unit x) ((e _).trans (polar_mid x))⟩

end
end Tame.Brown

end
