module

public import Intrexagon.UniformGuards

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k y z L l r R : ℝ} {m : Mode} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}

structure NearShort (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L a l t r R : ℝ) : Prop
    extends ShortFrame J K p m L a l t r R where
  arc : ClearArc J K p L t R
  share : ∀ i ∈ Icc L R, Shares (signal J K p) t i
  before : (∃ d ∈ Ico t r, StraddleB J K p m l d) ∨
    ∀ j ∈ Ico L t, Flat (signal J K p) j
  distinct : proj J K p l ≠ proj J K p r ∨ Quiet J K p t (proj J K p l) ∨
    (UpperCut J K p L l t ∧ Recurs (signal J K p) L t R ∧ Recurs (-signal J K p) L t R)

theorem Short.near (u : Short J K p m L a l t d r R) (v : MoveData J K p t m)
    (z : Secluded J K p L t R) (ll : L < l) (rr : r < R)
    (diff : proj J K p l ≠ proj J K p r ∨ Quiet J K p t (proj J K p l)) :
    NearShort J K p m L a l t r R :=
  ⟨u.frame v z.toTarget ll rr,z.toClearArc,z.share,.inl ⟨d,⟨u.td,u.gap⟩,u.b⟩,diff.imp_right Or.inl⟩

theorem UpperShort.near (u : UpperShort J K p m L a l t r R) (v : MoveData J K p t m)
    (z : Stable J K p L t R) (ll : L < l) (lt : l < t) (rr : r < R) :
    NearShort J K p m L a l t r R := by
  have h := u.frame v z.toTarget ll lt rr
  exact ⟨h,z.toClearArc,z.share,
    u.high.guard.imp (fun b => ⟨t,⟨le_rfl,h.tr⟩,.inl b⟩) z.flat_left,.inr (.inr ⟨u.high,z.positive,z.negative⟩)⟩

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.gap (it : i < t) (tj : t < j) :
    NonflatGap (level J K p k) i j := by
  by_cases e : k = 0
  · rw [e,level_zero]
    exact gap_at (q.arc.v.not_flat q.arc.fail) it tj
  exact ⟨t,⟨it,tj⟩,fun y =>
    e ((((q.tgt.live t ⟨q.tgt.lt.le,q.tgt.tr.le⟩).level_iff.mp y).symm).trans q.center)⟩

theorem NearShort.flat (side : UniformSide J K p s (Icc L R)) :
    FlatErrors J K p (Ioo l r) (wings L l r R) := by
  intro j mj i mi b y
  rcases mj with h|h
  case inr => exact q.right_flat side mi h b y
  exact q.arc.left_flat q.sur q.lt q.frame.right q.share q.before q.noF side h mi b y

end
end Tame.Level

end
