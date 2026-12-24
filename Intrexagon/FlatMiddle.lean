module

public import Intrexagon.NearShort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x z L l r R : ℝ} {m : Mode} {I P : Set ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem UniformSide.low (side : UniformSide J K p s I)
    (cl : closure P ⊆ I) (z : Flat (level J K p 0) j) : LowSafe J K p 0 P j s := by
  intro i mi _
  have flat : Flat (orients s (level J K p 0)) j := by
    cases s
    · exact z.neg
    exact z
  refine ⟨(flat_iff.mp flat).1,fun h => side _ (cl mi) ?_⟩
  simpa only [orients_not,plus_neg] using h.plus

theorem WingPlan.together (v : TwoRanks J K p I (Ioo l r) (wings L l r R))
    (sg : Signed m k) (h : WingPlan J K p k l r (wings L l r R) s) :
    ClearLevel J K p m I (Ioo l r) (wings L l r R) k := by
  apply v.entire sg
  intro M u
  let d := threeDirections l r s none s
  refine ⟨d,?_⟩
  intro i mi j mj b e
  have a := (three_in (u := s) (w := none) (v := s) mi).self_of_nhds
  have q : ∀ᶠ x in 𝓝 j, d x = some (!s) :=
    mj.elim (fun t => three_left t.2) (fun t => three_right (mi.1.trans mi.2) t.1)
  exact ⟨s,by simp [d,a],by simp [q.self_of_nhds],
    Or.inr ⟨q,(h i mi j mj b e).retained u v mj (b.on.trans e)⟩⟩

theorem NearShort.central (q : NearShort J K p m L a l t r R)
    (miss : t ∉ bothSet (signal J K p)) : MiddleLevel J K p m L l r R 0 := by
  obtain ⟨s,side⟩ := q.arc.one_sign q.share miss
  apply WingPlan.together (s := s) q.ranks (.inl rfl)
  exact fun _ mi _ mj b e => side.low
    (closure_minimal q.ranks.tk.first q.ranks.tk.comp.isClosed) (q.flat side _ mj _ mi b e)

end
end Tame.Level

end
