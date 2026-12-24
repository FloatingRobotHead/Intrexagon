module

public import Tame.StandardTorusPhase
public import Tame.StandardTorusSourceAngles
public import Tame.StandardTorusHeights
public import Tame.StandardTorusProfiles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.OneHole.Extraction.SideDiagram
open Set Real Tame.Diagram StandardMatch
noncomputable section

noncomputable def triangleMark (v : Plane) := (triangleGauge (unalignCentered v))⁻¹ • unalignCentered v
noncomputable def pentagonMark (v : Plane) := (pentagonGauge (unalignCentered v))⁻¹ • unalignCentered v

def branchHeight (c : ℝ) (v : Plane) :=
  if 0 ≤ c then triangleUpperHeight (triangleMark v) else -pentagonUpperHeight (pentagonMark v)

def polygonHeight (t : ℝ) :=
  let z := branchHeight (cos t) (cos (2*t),sin (2*t))
  if 0 ≤ sin t then z else -z

theorem seamMarks :
    triangleUpperHeight (triangleMark (1,0)) = 0 ∧ pentagonUpperHeight (pentagonMark (1,0)) = 0 ∧
    triangleUpperHeight (triangleMark (-1,0)) = 1 ∧ pentagonUpperHeight (pentagonMark (-1,0)) = -1 := by
  norm_num [triangleMark,pentagonMark,unalignCentered,triangleGauge,pentagonGauge,Prod.smul_mk,
    triangleUpperHeight,pentagonUpperHeight]

theorem continuous_polygonHeight : Continuous polygonHeight := by
  have cd : Continuous undoRay := unalign_continuous.comp (by fun_prop :
    Continuous fun x : ℝ => (cos (2*x),sin (2*x)))
  have cT : Continuous (sheetPoint triangleGauge) :=
    ((gauges_continuous.1.comp cd).inv₀ (fun x => (gauges_pos (undoRay_ne x)).1.ne')).smul cd
  have cP : Continuous (sheetPoint pentagonGauge) :=
    ((gauges_continuous.2.comp cd).inv₀ (fun x => (gauges_pos (undoRay_ne x)).2.ne')).smul cd
  obtain ⟨t,p,t',p'⟩ := seamMarks
  have c : Continuous fun x => branchHeight (cos x) (cos (2*x),sin (2*x)) := by
    apply continuous_if_le continuous_const continuous_cos
    · exact ((by unfold triangleUpperHeight; fun_prop : Continuous triangleUpperHeight).comp cT).continuousOn
    · exact ((by unfold pentagonUpperHeight; fun_prop : Continuous pentagonUpperHeight).comp cP).neg.continuousOn
    intro x e
    have h : (cos (2*x),sin (2*x)) = (-1,0) := by simp [cos_two_mul,sin_two_mul,←e]
    rw [h,t',p',neg_neg]
  apply continuous_if_le continuous_const continuous_sin c.continuousOn c.neg.continuousOn
  intro x e
  have h : (cos (2*x),sin (2*x)) = (1,0) := by simp [cos_two_mul_eq_one_sub,sin_two_mul,←e]
  simp only [Pi.neg_apply,h,branchHeight,t,p,neg_zero,ite_self]

end
end Tame.OneHole.Extraction.SideDiagram

end
