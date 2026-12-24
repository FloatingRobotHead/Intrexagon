module

public import Intrexagon.ExteriorTests

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {P : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

variable {flag : Bool}
variable (q : AtRight J K p m k L a l t r R)
variable (w0 : TurnPlan J K p k L a l t r R α θ flag duty)
variable (u : AfterFirst J K p k L l t r R f α θ duty)
include q w0 u

theorem AfterFirst.outer_after (e : SelectSweep m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ
      (lowDuty J K p l r flag θ))
    (x : MClash f k L l r R i j) (h : j < r ∨ flag = false)
    (y : Assigned t α duty i s) :
    ReadsSide J K p k (M ∘ f) (wings L l r R) j (!s) := by
  have a := u.outer j (q.ranks.tk.last x.last) (!s)
  by_cases z : s = θ
  · subst s
    exact e.read a q.ranks.tk.last ((lowDuty_compatible h).mono fun _ o _ => o)
  have b := (q.read_pair u.toCurrent x).1
  have eq : proj J K p i = proj J K p l := by
    by_contra ne
    exact z (u.chosen i j x (.inr (.inl ne)) s y)
  exact e.dormant a q.ranks.tk.last
    ((lowDuty_preserves w0.different b.low (b.same.trans eq) h).mono fun _ o _ => o)

theorem AfterFirst.ready (e : SelectSweep m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ
      (lowDuty J K p l r flag θ))
    (g : Filtered m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ
      (LowTarget J K p l r flag)) :
    ReadyMiddle J K p k L l t r R (M ∘ f) α duty := by
  have h := lowDuty_preserves (flag := flag) (θ := θ) w0.different
    (q.tgt.live l q.frame.cuts.1) rfl (.inl q.frame.gap)
  refine ⟨u.toCurrent.after q.frame g,
    e.protected u.atLeft q.ranks.tk.first (fun _ => lowDuty_off),
    fun _ => e.dormant (u.outer l q.frame.cuts.1 _) q.ranks.tk.last
      (h.mono fun _ o _ => o),?_,?_⟩
  · intro i j x s y
    have a := remaining_side x.last q.frame.gap (not_or.mp (x.kept g)).1
    have b := u.inner i x.first (q.read_pair u.toCurrent (x.old g)).2 s y
    exact (e.protected b q.ranks.tk.first (fun _ => lowDuty_off)).both
      (u.outer_after q w0 e (x.old g) a y) (u.rule q w0 (x.old g) a y)
  intro i j x s y b
  have z := (q.read_pair u.toCurrent (x.old g)).1.same.trans b.same.symm
  exact (x.kept g (.inr (Nearer.right w0.different z))).elim

theorem AfterFirst.finish (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ M, Cleanup m M f (Icc L R) (Ioo l r) (wings L l r R) {k} (planes V) δ := by
  obtain ⟨M,e,g⟩ := (u.low_plan q w0).move u.ranks q.dist.1 c n (half_pos pos)
  obtain ⟨N,z⟩ := (u.ready q w0 e g).done q w0.labels c n (half_pos pos)
  exact ⟨M.trans N,g.then_finish z⟩

omit u in
theorem TurnPlan.clear : MiddleLevel J K p m L l r R k := by
  intro M x V c n δ pos
  obtain ⟨N,h,g⟩ := w0.first_step q x c n (half_pos pos)
  obtain ⟨P,y⟩ := h.finish q w0 c n (half_pos pos)
  exact ⟨N.trans P,g.then_finish y⟩

omit u w0 in
theorem AtRight.clear : MiddleLevel J K p m L l r R k := by
  rcases q.reduction with z|⟨α,θ,flag,d,w⟩
  · exact z
  exact w.clear q

omit q u w0 in
theorem right_cut_level : RightCutLevel := by
  intro J K p m L a l t r R h d n
  exact AtRight.clear ⟨h,rfl,d,n⟩

omit q u w0 in
theorem after_right (other : FinishShort) : ThreeCases :=
  after_levels right_cut_level other

end
end Tame.Level

end
