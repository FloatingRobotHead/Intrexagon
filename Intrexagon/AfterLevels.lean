module

public import Intrexagon.OffRight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a d x z L l r R : ℝ} {m : Mode} {g : ℝ → Strip} {v : Z}
variable {h : ℝ → ℝ}

def RightCutLevel : Prop :=
  ∀ {J K p m L a l t r R}, NearShort J K p m L a l t r R →
    Distinguished J K p m (ordinate J K p r) → Nonquiet J K p t (ordinate J K p r) →
    MiddleLevel J K p m L l r R (ordinate J K p r)

def FinishShort : Prop :=
  ∀ {J K p L a l t r R}, NearShort J K p .plane L a l t r R →
    MoveData J K p t .plane → (ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) →
    SignedMiddle J K p .plane L l r R → Inward J K p L l t r R

theorem NearShort.finish (q : NearShort J K p m L a l t r R) (v : MoveData J K p t m)
    (sign : RightCutLevel) (other : FinishShort) : Inward J K p L l t r R := by
  have sg := q.except_right (sign q)
  by_cases o : m = .plane ∧ (ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0)
  · obtain ⟨rfl,h⟩ := o
    exact other q v h sg
  apply q.inward v sg
  intro e
  have n : ¬ (ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) := fun h => o ⟨e,h⟩
  rw [not_or,not_not,not_not] at n
  exact FinishMiddle.on_line n.1 n.2 e

theorem after_levels (sign : RightCutLevel) (other : FinishShort) : ThreeCases := by
  apply after_cover
  · intro J K p t m L l r R a d v z ll rr g x
    exact (g.near v z ll rr x).finish v sign other
  intro J K p t m L l r R a v z ll lt rr g
  exact (g.near v z ll lt rr).finish v sign other

end
end Tame.Level

end
