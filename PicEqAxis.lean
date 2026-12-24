module

public import PicEqStation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Displacement Split
noncomputable section

def NearAxis (f : Fin 6 → ℝ × ℝ) (rev : Bool) (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧
    if rev then ∀ i : Fin 6, i < 5 → 0 < Displacement.det (f i) (x,y)
    else ∀ i : Fin 6, 0 < i → 0 < Displacement.det (x,y) (f i)

variable {K : Knot} (D : ConeTest K)

def unsigned (z : TestPoint D.τ) : Fin 6 → ℝ × ℝ :=
  Model.changed D.p (D.distAt false z) (D.distAt true z) (D.sample false z) (D.sample true z)

theorem sectors_at (reg : D.Regular) (z : D.S) : Model.Sectors (D.unsigned z.val) :=
  (reg.real _ z.property).fit.sectors

end
end Tame.Ray.Box.ConeTest

end
