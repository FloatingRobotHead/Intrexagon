module

public import SweepTripleAlgebra
public import Tame.ContinuousChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split Lift
noncomputable section

abbrev Clock := Fin 6 → ℝ

def longitudinal (A W Z : Space) (p : ℝ) := (1-p) • W + p • Z - A
def transverse (W Z : Space) (b : Bool) := if b then Z-W else -(Z-W)

def stationFactor (c : ℝ) (A W : Space) (r : ℝ) := 1 + r / max c ‖W-A‖

def ideal (A W Z : Space) (b : Bool) (p μ s : ℝ) :=
  outer A (longitudinal A W Z p) (transverse W Z b) μ s

theorem ideal_other (A W Z : Space) (b : Bool) (p μ s : ℝ) :
    ideal A W Z (!b) p μ s =
      innerHit A (longitudinal A W Z p) (transverse W Z b) μ s := by
  cases b <;> simp [ideal,outer,innerHit,transverse,sub_eq_add_neg]

variable (K : Knot) (c p μ κ : ℝ) (b : Bool)

def moved (u : ℝ × Model.Point) (x : Clock × ℝ) :=
  Split.sample c (K.curve (x.1 0)) (K.curve (x.1 0 + u.1)) (K.curve (x.1 3)) (K.curve (x.1 4))
    (if b then κ else 1-κ) (if b then -1 else 1) x.2 p μ u.2

theorem collapsed (t : Clock) (r : ℝ) :
    moved K c p μ κ b 0 (t,r) =
      ideal (K.curve (t 0)) (K.curve (t 3)) (K.curve (t 4)) b p μ
        (stationFactor c (K.curve (t 0)) (K.curve (t 3)) r) := by
  have same (A W : Space) (k : ℝ) : vector A A W k = W-A := by
    unfold vector
    rw [← add_smul,sub_add_cancel,one_smul]
  have mid (A : Space) : (1/2 : ℝ) • (A+A) = A := by
    rw [← two_smul ℝ,one_div,inv_smul_smul₀ two_ne_zero]
  unfold moved ideal outer Split.sample longitudinal stationFactor
  simp only [Prod.fst_zero,Prod.snd_zero,add_zero,frameMap_apply,mid,model,station,same,
    sub_self,smul_zero]
  cases b <;> simp only [transverse,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,
    neg_smul,smul_neg,sub_eq_add_neg,neg_neg,add_assoc]

theorem moved_cont (hc : 0 < c) :
    Continuous (fun z : (ℝ × Model.Point) × Clock × ℝ => moved K c p μ κ b z.1 z.2) := by
  have T (j : Fin 6) : Continuous (fun z : (ℝ × Model.Point) × Clock × ℝ => z.2.1 j) :=
    (continuous_apply j).comp continuous_snd.fst
  exact sample_cont hc (K.continuous.comp (T 0))
    (K.continuous.comp ((T 0).add continuous_fst.fst))
    (K.continuous.comp (T 3)) (K.continuous.comp (T 4)) continuous_const continuous_const
    continuous_snd.snd continuous_const continuous_const continuous_fst.snd

end
end Tame.Ray.Box.ScaleArray.Sweep

end
