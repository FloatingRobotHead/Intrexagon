module

public import Tame.SixTimes
public import Tame.CompactSplit
public import Tame.SmallModel
public import RayEscapes
public import Winding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

variable {τ w : ℝ}

def orderedTimes (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ) (a b : Time) :=
  six x.1 a b (offset hw hw' x false) (offset hw hw' x true)

structure Realized (K : Knot) (hw : 0 < w) (hw' : w < 1/2) (σ c p μ : ℝ)
    (κ : Time) (E : Errors τ) (x : FrameBase τ) (a b : Time) (r s : ℝ) : Prop where
  gaps : Gaps x.1 a b σ
  redRange : r ∈ Icc 0 (lastStation K)
  blueRange : s ∈ Icc 0 (lastStation K)
  clearRed : 2*c < ahead (first K x.1) (travel K (x.1,offset hw hw' x false))
    (second K x.1) (direction K x.1) (1-κ.val)
  clearBlue : 2*c < ahead (first K x.1) (travel K (x.1,offset hw hw' x false))
    (second K x.1) (direction K x.1) κ.val
  fit :
    let A := first K x.1
    let U := travel K (x.1,offset hw hw' x false)
    let W := second K x.1
    let B := station c A U W (1-κ.val) r
    let D' := station c A U W κ.val s
    Fit K (orderedTimes hw hw' x a b) p B D'
      (V μ κ.val B + E false x r) (D μ κ.val D' + E true x s)

end
end Tame.Ray.Split

end
