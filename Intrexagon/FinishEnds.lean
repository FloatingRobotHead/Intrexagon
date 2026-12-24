module

public import Intrexagon.InnerRepair
public import Intrexagon.OrdinaryOuter

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a i j k y z L l r R : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u : Z}

theorem PreparedPair.right_last (h : PreparedPair J K p L l t r R f)
    (n : ordinate J K p r ≠ 0)
    (e : LastVisits J K p L l t r R) : Repairable f L l r R r := by
  intro δ pos
  obtain ⟨i,m,y⟩ := isCompact_Icc.exists_isMaxOn ⟨r,h.frame.cuts.2⟩ h.frame.cont.fst
  have base (j) (mj : j ∈ Icc L R) : (f j).1 < (f i).1 + 1 :=
    (y mj).trans_lt (lt_add_one _)
  obtain ⟨A,z,q,fix,s⟩ := h.clean_inner n e base pos
  by_cases hit : ((A ∘ f) r).2 ∈ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)
  · exact finish_inner_shift h.toMiddleData q fix pos s hit
  exact ⟨A,q.repair h.toMiddleData (fun _ m => .inl m) fix hit⟩

theorem finish_ends : FinishEnds :=
  fun e h => h.except_last e h.right_last

end
end Tame.Level

end
