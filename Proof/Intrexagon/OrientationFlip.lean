module

public import Intrexagon.OrientationGlue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
open scoped OnePoint
noncomputable section
variable {x y z v : R3} {D : Set R3} {A : Piece} {f g : R3 → R3} {r t s : ℝ}
variable {φ : R3 → ℝ} {h : R3 → R3}

def flip3 : R3 →ₗ[ℝ] R3 :=
  let i : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  i.prodMap (i.prodMap ((-1 : ℝ) • i))

theorem flip_apply (x : R3) : flip3 x = (x.1,x.2.1,-x.2.2) := by
  change (x.1,x.2.1,(-1:ℝ) * x.2.2) = _
  simp

@[simp] theorem twice (x) : flip3 (flip3 x) = x := by simp [flip_apply]
@[simp] theorem flip_norm (x) : ‖flip3 x‖ = ‖x‖ := by simp [flip_apply,Prod.norm_def]
theorem flip_cont : Continuous flip3 := flip3.continuous_of_finiteDimensional

theorem flip_sign (A : Piece) : detSign (A.comp flip3.toAffineMap) = -detSign A := by
  have t : flip3.det = -1 := by
    unfold flip3
    dsimp only
    rw [LinearMap.det_prodMap,LinearMap.det_prodMap,LinearMap.det_smul]
    simp
  change Sides.dir (A.linear.comp flip3).det = _
  rw [LinearMap.det_comp,t,mul_neg_one,dir_flip]
  rfl

theorem Trace.flip (p : Trace f φ (flip3 x) s) : Trace (f ∘ flip3) φ x (-s) := by
  obtain ⟨D,o,m,h,a,b⟩ := p
  have v : MapsTo flip3 (flip3 ⁻¹' D) D := fun _ n => n
  refine ⟨_,o.preimage flip_cont,m,h ∘ flip3,⟨a.cont.comp flip_cont.continuousOn v,
    a.inj.comp (show Injective flip3 from LeftInverse.injective (g := flip3) twice).injOn v,
    Form.comp (y := flip3) a.pl (Writes.affine _ id flip3.toAffineMap) v,?_,?_⟩,?_⟩
  · intro y m j
    exact a.trace _ m (by rwa [cube_iff,flip_norm,← cube_iff])
  · intro y m
    change φ (h (flip3 y)) = side y
    rw [a.sides _ m,side,side,flip_norm]
  intro y i A j
  have K : h =ᶠ[𝓝 (flip3 y)] ⇑(A.comp flip3.toAffineMap) := by
    have t := flip_cont.tendsto (flip3 y)
    rw [twice] at t
    filter_upwards [t.eventually j] with z l
    change h (flip3 (flip3 z)) = A (flip3 z) at l
    rwa [twice] at l
  have r := b _ i _ K
  rwa [flip_sign,neg_eq_iff_eq_neg] at r

end
end Tame.Orientation

end
