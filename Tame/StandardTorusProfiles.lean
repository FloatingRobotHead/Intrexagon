module

public import Mathlib.Tactic.Tauto
public import Tame.StandardBraidView

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.OneHole.Extraction.SideDiagram
open Set
noncomputable section

def triangleGauge (p : ScreenPlane) : ℝ :=
  max ((|p.2-p.1|-(p.1+p.2))/2) ((p.1+p.2)/6)

def pentagonGauge (p : ScreenPlane) : ℝ :=
  max (|p.2-p.1|/4) (max ((p.1+p.2)/4) ((-|p.2-p.1|-(p.1+p.2))/2))

theorem gauges_swap (x y : ℝ) :
    triangleGauge (y,x) = triangleGauge (x,y) ∧
    pentagonGauge (y,x) = pentagonGauge (x,y) := by
  simp only [triangleGauge,pentagonGauge,add_comm y x,abs_sub_comm x y,and_self]

theorem gauges_pos {p : ScreenPlane} (pn : p ≠ 0) : 0 < triangleGauge p ∧ 0 < pentagonGauge p := by
  have a := le_abs_self (p.2-p.1)
  have b := neg_le_abs (p.2-p.1)
  constructor <;> by_contra! h <;>
    simp only [triangleGauge,pentagonGauge,max_le_iff] at h <;>
    apply pn <;> apply Prod.ext <;> change _ = (0:ℝ) <;> linarith

theorem gauges_continuous : Continuous triangleGauge ∧ Continuous pentagonGauge := by
  constructor
  · unfold triangleGauge; fun_prop
  · unfold pentagonGauge; fun_prop

theorem gauges_smul (p : ScreenPlane) {t : ℝ} (ht : 0 ≤ t) :
    triangleGauge (t • p) = t * triangleGauge p ∧
    pentagonGauge (t • p) = t * pentagonGauge p := by
  constructor <;>
    simp only [triangleGauge,pentagonGauge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      ← mul_sub,← mul_add,abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht,
      ← mul_div_assoc, ← mul_neg]

end
end Tame.OneHole.Extraction.SideDiagram

end
