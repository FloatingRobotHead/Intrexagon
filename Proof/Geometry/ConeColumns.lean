module

public import ConeTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Split
noncomputable section

variable {K : Knot} (D : ConeTest K)

theorem time_cont (i : Fin 6) : Continuous (fun z => D.time z i) :=
  (continuous_apply (modelToCyclic i)).comp (timesOf_cont D.hw D.hs)

theorem distAt_cont (i : Bool) : Continuous (D.distAt i) :=
  by
    have h := (D.scale_cont i).comp
      (((vertices_continuous K D.w).comp continuous_fst).prodMk (D.value_cont i))
    simpa only [distAt,Function.comp_def,Function.uncurry] using! h

theorem sample_cont (i : Bool) : Continuous (D.sample i) :=
  ((continuous_nominal D.hc D.μ D.κ i).comp
    (((vertices_continuous K D.w).comp continuous_fst).prodMk (D.value_cont i))).add
      ((D.ce i).comp (continuous_fst.prodMk (D.value_cont i)))

theorem cols_cont_at {z : TestPoint D.τ} (r : D.Real z) (i : Fin 6) :
    ContinuousAt (fun y => D.cols y i) z :=
  signedCols_tendsto D.p ((D.distAt_cont false).tendsto z) ((D.distAt_cont true).tendsto z)
    ((D.sample_cont false).tendsto z) ((D.sample_cont true).tendsto z)
    (zero_lt_one.trans r.fit.beyondRed).ne' (zero_lt_one.trans r.fit.beyondBlue).ne' i

theorem cols_independent {z : TestPoint D.τ} (r : D.Real z) :
    Displacement.Independent (D.cols z) :=
  signedCols_independent r.fit.sectors

end
end Tame.Ray.Box.ConeTest

end
