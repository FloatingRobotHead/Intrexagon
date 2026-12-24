module

public import Tame.Stability
public import Mathlib.Algebra.Field.Periodic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram
open Set
abbrev Plane := ℝ × ℝ

def planar (x : Space) : Plane := (x 0,x 1)
def liftPoint (p : Plane) (h : ℝ) : Space := !₂[p.1,p.2,h]

def heightChart : Space ≃ₜ (ℝ × Plane) where
  toFun x := (x 2, planar x)
  invFun p := liftPoint p.2 p.1
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by unfold planar; fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro k
    fin_cases k <;> simp <;> fun_prop

theorem diagram_motion (H : Time → (ℝ × Plane) ≃ₜ (ℝ × Plane))
    (cf : Continuous fun z : Time × ℝ × Plane => H z.1 z.2)
    (ci : Continuous fun z : Time × ℝ × Plane => (H z.1).symm z.2)
    (start : ∀ p, H 0 p = p) (S : Set Space) :
    AmbientIsotopic S ((fun x => heightChart.symm (H 1 (heightChart x))) '' S) := by
  have c := continuous_fst.prodMk (heightChart.continuous.comp
    (continuous_snd (X := Time)))
  refine ⟨fun t => (heightChart.trans (H t)).trans heightChart.symm,
    heightChart.symm.continuous.comp (cf.comp c),
    heightChart.symm.continuous.comp (ci.comp c),?_,rfl⟩
  intro x
  change heightChart.symm (H 0 (heightChart x)) = x
  rw [start,Homeomorph.symm_apply_apply]

theorem lift_plane_motion (F : Time → Plane ≃ₜ Plane)
    (cf : Continuous fun z : Time × Plane => F z.1 z.2)
    (ci : Continuous fun z : Time × Plane => (F z.1).symm z.2)
    (start : ∀ p, F 0 p = p) (S : Set Space) :
    AmbientIsotopic S ((fun x => liftPoint (F 1 (planar x)) (x 2)) '' S) :=
  diagram_motion (fun t => (Homeomorph.refl ℝ).prodCongr (F t))
    (continuous_snd.fst.prodMk (cf.comp (continuous_fst.prodMk continuous_snd.snd)))
    (continuous_snd.fst.prodMk (ci.comp (continuous_fst.prodMk continuous_snd.snd)))
    (fun p => Prod.ext rfl (start p.2)) S

end Tame.Diagram

namespace Tame.Diagram
open Set Real

noncomputable def radius (t : ℝ) := 2+cos (3*t)
noncomputable def torusScreen (t : ℝ) : ℝ × ℝ := (radius t*cos (2*t),radius t*sin (2*t))
noncomputable def torusHeight (t : ℝ) := sin (3*t)

end Tame.Diagram

namespace Tame.OneHole
open Set Diagram Real
noncomputable def refPoint (m : Bool) (t : ℝ) : Space :=
  liftPoint (torusScreen t) (if m then -torusHeight t else torusHeight t)

private theorem ref_range (m : Bool) : range (refPoint m) = torusTrefoil m := rfl

theorem ref_period (m : Bool) : Function.Periodic (refPoint m) (2*π) := by
  intro t
  have s (n : ℕ) : sin ((n:ℝ)*(t+2*π)) = sin ((n:ℝ)*t) := by
    rw [mul_add, sin_add_nat_mul_two_pi]
  have c (n : ℕ) : cos ((n:ℝ)*(t+2*π)) = cos ((n:ℝ)*t) := by
    rw [mul_add, cos_add_nat_mul_two_pi]
  have c2 := c 2; have c3 := c 3; have s2 := s 2; have s3 := s 3
  norm_num at c2 c3 s2 s3
  simp only [refPoint,torusScreen,radius,torusHeight,c2,c3,s2,s3]

theorem continuous_refPoint (m : Bool) : Continuous (refPoint m) := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi; intro i
  cases m <;> fin_cases i <;> simp [torusScreen,radius,torusHeight] <;> fun_prop

instance compactRef (m : Bool) : CompactSpace (torusTrefoil m) := by
  apply isCompact_iff_compactSpace.mp
  rw [←ref_range,←(ref_period m).image_Icc (by positivity) 0]
  exact isCompact_Icc.image (continuous_refPoint m)

end Tame.OneHole

end
