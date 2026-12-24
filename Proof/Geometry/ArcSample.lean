module

public import SliceCoordinates
public import SweepTripleAlgebra
public import MarkerPair
public import MarkerNeighborhood

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology Set Ray.Box.ScaleArray.Sweep
noncomputable section

def SignedFive (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (p : Fin 5 → ℝ) : Prop :=
  (∀ a, H (K.curve (p a)) = d) ∧
  ∃ (m : ℝ) (b : Bool), Inserted b m p ∧ d < H (K.curve m) ∧ TestSigns b (H ∘ K.curve) d p

theorem SignedFive.trefoil {K : Knot} {H L X : Space →ₗ[ℝ] ℝ} {P : Space}
    {d e a f b p u y z : ℝ} (sg : SignedFive K H d ![e,a,f,b,p])
    (hp : K.curve p = P) (hu : u ∈ Ioo (0:ℝ) 1)
    (ly : u * L (K.curve e - P) = y) (xy : u * X (K.curve e - P) = z) :
    let v := L (K.curve a - P)
    let t := L (K.curve b - P)
    let q := slope L X P (K.curve a)
    let r := slope L X P (K.curve b)
    cutForm L X y z t r (K.curve f - P) = t*(z-r*y) ∧ L (K.curve f - P) < y →
    y < v → 0 < v → v < t → (q-r)*v ∈ uIoo 0 ((z-r*y)*(t-v)/(t-y)) →
    Minor.HasCertificate K := by
  intro v t q r cut hy hv ht slice
  have xv : X (K.curve a - P) = q*v := (div_mul_cancel₀ _ hv.ne').symm
  have xg : X (K.curve b - P) = r*t := (div_mul_cancel₀ _ (hv.trans ht).ne').symm
  subst P
  obtain ⟨plane,m,c,ord,above,signs⟩ := sg
  let Y := u • K.curve e + (1-u) • K.curve p
  have diff : Y - K.curve p = u • (K.curve e - K.curve p) := by dsimp [Y]; module
  have geo := slice_geometry (L := L) (X := X) (Y := Y) (P := K.curve p)
    (E := K.curve e) (Q := K.curve a) (G := K.curve b) (F := K.curve f)
    above.ne' (plane 0) (plane 1) (plane 2) (plane 3) (plane 4) hu rfl (by rw [diff,map_smul,smul_eq_mul]; exact ly)
    (by rw [diff,map_smul,smul_eq_mul]; exact xy) rfl xv rfl xg cut.1 cut.2 hy hv ht slice
  exact StrictAt.trefoil (K := K) (p := ![e,a,f,b,p]) (m := m) geo ord plane above signs

end
end Tame.Triangle

end
