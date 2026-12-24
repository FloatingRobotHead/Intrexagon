module

public import Intrexagon.OuterResult

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {B : Set ℝ} {δ ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

variable {w γ : ℝ}

theorem shift_collar {D V : Set ℝ} (c : ContinuousOn g (Icc L R))
    (free : Tip.MissHeight g (Icc L R) u w) (ne : v ≠ u)
    (k : IsCompact D) (sub : D ⊆ Icc L R) (op : IsOpen V)
    (side : ∀ i ∈ D, (g i).2 = u → (g i).1 ∈ V) :
    ∃ ε > 0, ε < dist v u ∧
      (∀ i ∈ Icc L R, (g i).2 ∈ closedBall u ε → (g i).1 < w-ε ∨ w+ε < (g i).1) ∧
      ∀ i ∈ D, (g i).2 ∈ closedBall u ε → (g i).1 ∈ V := by
  obtain ⟨d,p,gap⟩ := free.room isCompact_Icc c
  obtain ⟨a,q,mem⟩ := Tip.localize (p := fun j => (g j).1 ∈ V) k (c.snd.mono sub)
    (fun i m e => (c.fst.mono sub i m).eventually (op.mem_nhds (side i m e)))
  obtain ⟨ε,pos,h⟩ := exists_between (lt_min (dist_pos.mpr ne) (lt_min p q))
  obtain ⟨ex,h'⟩ := lt_min_iff.mp h
  obtain ⟨x,y⟩ := lt_min_iff.mp h'
  refine ⟨ε,pos,ex,?_,fun _ m t => mem _ m (closedBall_subset_ball y t)⟩
  intro i m t
  have b := x.trans_le (gap i m ((mem_closedBall.mp t).trans_lt x))
  rcases lt_abs.mp b with l|l
  · left; linarith
  right; linarith

theorem rigid_clear (h : MiddleData J K p L l t r R f)
    (y : Horizontal (wall (f r).2 δ) M)
    (th : ∀ v, Thin (M ∘ f) (Icc L R) v)
    (k : RigidPairs f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) M)
    (m : ((M ∘ f) r).2 ∉ ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R)) :
    Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ M :=
  ⟨y.approx,y.height,y.fixed,th,k.framed y.height h.frame.pieces h.weak,m⟩

end
end Tame.Level

end
