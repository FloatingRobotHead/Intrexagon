module

public import Intrexagon.AngularScene

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {t a b c x z v r : ℝ} {F : Set ℝ} {A B : Pt} {C U : Set Pt}
open Graph

structure Axis where
  a : ℝ
  b : ℝ
  g : ℝ → ℝ
  σ : ℝ
  nz : b ≠ 0
  sign : σ ≠ 0

namespace Axis
variable {F : Axis} {X Y : Pt}

def Shows (F : Axis) (C : Set Pt) (A : Pt) := GraphAt C A F.a F.b F.g
def axis (F : Axis) := F.σ • (F.a,F.b)
def col (F : Axis) (X : Pt) := det X F.axis
def gap (F : Axis) (X : Pt) :=
  ((shear F.a F.b X).2 - F.g (shear F.a F.b X).1)/F.σ
def line (F : Axis) (x : ℝ) :=
  unshear F.a F.b (x/(F.σ*F.b),F.g (x/(F.σ*F.b)))
def round (F : Axis) (X : Pt) := F.line (F.col X)

theorem col_ct (F : Axis) : Continuous F.col := by unfold col det; fun_prop

theorem col_eq (F : Axis) (X : Pt) :
    F.col X = F.σ*F.b*(shear F.a F.b X).1 := by
  simp only [col,det,axis,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,shear]
  have := F.nz
  field_simp

theorem col_sub (F : Axis) (X Y : Pt) : F.col (X-Y) = F.col X - F.col Y := by
  simp only [col,det_form,map_sub]

theorem col_add (F : Axis) (X Y : Pt) (r : ℝ) :
    F.col (X+r • Y) = F.col X + r * F.col Y := by
  simp only [col,det_form,map_add,map_smul,smul_eq_mul]

theorem undo_shear (F : Axis) (X : Pt) : shear F.a F.b (unshear F.a F.b X) = X := by
  simp [shear,unshear,div_eq_mul_inv,mul_assoc,inv_mul_cancel_left₀ F.nz]

theorem on_line (F : Axis) (x : ℝ) : F.col (F.line x) = x := by
  rw [F.col_eq,line,F.undo_shear]
  exact mul_div_cancel₀ _ (mul_ne_zero F.sign F.nz)

theorem round_eq (F : Axis) (X : Pt) :
    F.round X = unshear F.a F.b ((shear F.a F.b X).1,F.g (shear F.a F.b X).1) := by
  rw [round,line,F.col_eq,mul_div_cancel_left₀ _ (mul_ne_zero F.sign F.nz)]

theorem round_fix (F : Axis) (e : F.g (shear F.a F.b X).1 = (shear F.a F.b X).2) :
    F.round X = X := by
  rw [F.round_eq,e,Prod.mk.eta]
  exact undo _ F.nz _

theorem translate (a b : ℝ) (X Y : Pt) (r : ℝ) :
    shear a b (X+r • Y) = shear a b X+r • shear a b Y := by
  rw [shear_eq,map_add,map_smul]

theorem up (a : ℝ) (n : b ≠ 0) (σ : ℝ) :
    shear a b (σ • (a,b)) = (0,σ) := by
  rw [shear_eq,map_smul]
  change σ • shear a b (a,b) = _
  simp [shear,div_mul_cancel₀ _ n,inv_mul_cancel₀ n]

theorem split (F : Axis) (X : Pt) : X = F.round X + F.gap X • F.axis := by
  apply (undo _ F.nz).injective
  rw [translate,F.round_eq,F.undo_shear,axis,up _ F.nz]
  ext <;> simp [gap,div_mul_cancel₀ _ F.sign]

theorem Shows.ct (h : F.Shows C A) : Continuous F.line := by
  have c := GraphAt.cont h
  unfold line unshear
  fun_prop

theorem Shows.fix (h : F.Shows C A) : ∀ᶠ B in 𝓝[C] A, F.round B = B :=
  (GraphAt.graph h).mono fun _ e => F.round_fix e

theorem Shows.along (h : F.Shows C A) :
    Tendsto F.line (𝓝 (F.col A)) (𝓝[C] A) := by
  intro U m
  have t := (continuous_id.tendsto (F.col A)).div_const (F.σ*F.b)
  have z : F.col A / (F.σ*F.b) = (shear F.a F.b A).1 := by
    rw [F.col_eq,mul_div_cancel_left₀ _ (mul_ne_zero F.sign F.nz)]
  simp only [id,z] at t
  change ∀ᶠ x in 𝓝 (F.col A), F.line x ∈ U
  filter_upwards [t.eventually (GraphAt.interval h U m)] with x ⟨B,b,e⟩
  change unshear F.a F.b (x/(F.σ*F.b),F.g (x/(F.σ*F.b))) ∈ U
  change shear F.a F.b B = (x/(F.σ*F.b),F.g (x/(F.σ*F.b))) at e
  rwa [← e,undo _ F.nz B]

theorem Shows.round (h : F.Shows C A) : Tendsto F.round (𝓝 A) (𝓝[C] A) :=
  h.along.comp (F.col_ct.tendsto A)

end Axis
end
end Tame.Angle

end
