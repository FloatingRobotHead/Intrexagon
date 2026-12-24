module

public import Intrexagon.OuterRepair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a d i j k y z L l r R : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}

theorem PreparedPair.right_outer (h : PreparedPair J K p L l t r R f)
    (d : proj J K p l ≠ proj J K p r) (n : ordinate J K p r ≠ 0)
    (e : OuterWeak J K p L l r R) : Repairable f L l r R r := by
  intro δ pos
  have v := h.jointData d (.inr rfl) n
  obtain ⟨i,m,y⟩ := isCompact_Icc.exists_isMinOn ⟨r,h.frame.cuts.2⟩ h.frame.cont.fst
  have base (j) (mj : j ∈ Icc L R) : (f i).1 - 1 < (f j).1 :=
    (sub_lt_self _ one_pos).trans_le (y mj)
  obtain ⟨A,z,q,fix,s⟩ := v.clean_outer e base pos
  by_cases hit : ((A ∘ f) r).2 ∈ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)
  · exact finish_outer_shift h.toMiddleData q fix pos s hit
  exact ⟨A,q.repair h.toMiddleData (fun _ m => .inl m) fix hit⟩

theorem PreparedPair.right_ordinary (h : PreparedPair J K p L l t r R f)
    (d : proj J K p l ≠ proj J K p r) (n : ordinate J K p r ≠ 0)
    (e : RightOrdinary J K p L l r R) : Repairable f L l r R r := by
  obtain ⟨p,m|m|m⟩ := e
  · exact h.repair_forward d n p m
  · exact h.right_weak d n m
  exact h.right_outer d n m

theorem PreparedPair.except_last (h : PreparedPair J K p L l t r R f)
    (e : OrdinaryEnds J K p L l t r R)
    (finish : ordinate J K p r ≠ 0 → LastVisits J K p L l t r R → Repairable f L l r R r) :
    OpenLow f L l r R := by
  have d : (f l).2 ≠ (f r).2 := by
    rw [h.cuts _ (.inl rfl),h.cuts _ (.inr rfl)]
    exact e.distinct
  apply h.frame.of_repairs d (h.repair_left e)
  by_cases n : ordinate J K p r = 0
  · exact h.repair_clear (h.signed (.inr rfl) n)
  exact (e.right n).elim (h.right_ordinary e.distinct n) (finish n)

end
end Tame.Level

end
