module

public import Tame.TorusBase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram.StandardMatch
open Real Set
noncomputable section

noncomputable def mirrorPoint (t : ℝ) : torusTrefoil true :=
  ⟨liftPoint (torusScreen t) (-torusHeight t), ⟨t,rfl⟩⟩

theorem screen {s t : ℝ} (e : torusScreen s = torusScreen t) :
    cos (3*s) = cos (3*t) ∧ (cos (2*s),sin (2*s)) = (cos (2*t),sin (2*t)) := by
  have pos (x : ℝ) : 0 < radius x := by unfold radius; linarith [neg_one_le_cos (3*x)]
  have len (x : ℝ) : √((torusScreen x).1^2+(torusScreen x).2^2) = radius x := by
    simp only [torusScreen,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one,sqrt_sq (pos x).le]
  have r : radius s = radius t := by rw [←len,e,len]
  rw [torusScreen,torusScreen,r,Prod.mk.injEq] at e
  exact ⟨add_left_cancel r,Prod.ext (mul_left_cancel₀ (pos t).ne' e.1)
    (mul_left_cancel₀ (pos t).ne' e.2)⟩

theorem phase (t : ℝ) : (cos t,sin t) =
    (cos (3*t)*cos (2*t)+sin (3*t)*sin (2*t),sin (3*t)*cos (2*t)-cos (3*t)*sin (2*t)) := by
  rw [←cos_sub,←sin_sub,show 3*t-2*t=t by ring]

theorem common_phase {s t : ℝ} (e : torusScreen s = torusScreen t)
    (h : sin (3*s) = sin (3*t)) : (cos s,sin s) = (cos t,sin t) := by
  obtain ⟨r,d⟩ := screen e
  obtain ⟨a,b⟩ := Prod.mk.inj d
  rw [phase,phase t,r,h,a,b]

end
end Tame.Diagram.StandardMatch

end
