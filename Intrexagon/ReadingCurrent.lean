module

public import Intrexagon.CurrentLevel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {u v : Z}
variable {h : ℝ → ℝ} {w : ℝ}
variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.read_pair (h : Current J K p k L l r R f) (a : MClash f k L l r R i j) :
    Bond J K p j i ∧ ordinate J K p i = k := by
  obtain ⟨x,y⟩ := h.read i j a
  have b := a.bad
  have e := a.on
  unfold Objection at b
  rw [x,y] at b
  rw [x] at e
  exact ⟨⟨q.ranks.live _ (q.ranks.tk.last a.last),q.ranks.live _ (q.ranks.tk.first a.first),
    b.2.symm,b.1⟩,e⟩

theorem NearShort.read_low (h : Current J K p k L l r R f) (a : MClash f k L l r R i j)
    (mx : x ∈ closure (wings L l r R)) (u : Objection f i x) :
    Bond J K p x i ∧ ordinate J K p i = k := by
  by_cases low : x ∈ wings L l r R
  · exact q.read_pair h (a.otherLow u low)
  have y := h.ends _ (outer_boundary mx low) (u.on.trans a.on)
  have b := q.read_pair h a
  unfold Objection at u
  rw [(h.read _ _ a).1,y] at u
  exact ⟨⟨q.ranks.in_last mx,b.1.high,u.2.symm,u.1⟩,b.2⟩

theorem NearShort.read_high (h : Current J K p k L l r R f) (a : MClash f k L l r R i j)
    (mx : x ∈ closure (Ioo l r)) (u : Objection f x j) :
    Bond J K p j x ∧ ordinate J K p x = k := by
  by_cases high : x ∈ Ioo l r
  · exact q.read_pair h (a.otherHigh u high)
  have y := h.ends _ (middle_boundary mx high) (u.on.symm.trans a.low)
  have b := q.read_pair h a
  unfold Objection at u
  rw [(h.read _ _ a).2,y] at u
  have d : Bond J K p j x := ⟨b.1.low,q.ranks.in_first mx,u.2.symm,u.1⟩
  exact ⟨d,d.on.symm.trans (b.1.on.trans b.2)⟩

theorem NearShort.listed (x : i ∈ Ioo l r) (z : j ∈ wings L l r R)
    (b : Bond J K p j i) (sg : Signed m k) (e : ordinate J K p i = k) :
    Distinguished J K p m k := by
  subst k
  by_contra n
  have w := z.elim (fun v => (q.weak _ x).1 _ v) (fun v => (q.weak _ x).2 _ v)
  apply w n b
  exact b.off_list q.sur.reg.multi n fun h =>
    (n ⟨sg,.inl (by subst m; exact signed_plane sg)⟩).elim

theorem NearShort.by_listed
    (each : ∀ k ∈ cutLevels J K p l r, Distinguished J K p m k → Nonquiet J K p t k →
      MiddleLevel J K p m L l r R k) : SignedMiddle J K p m L l r R := by
  apply q.by_nonquiet
  intro k mk sg u
  by_cases d : Distinguished J K p m k
  · exact each _ mk d u
  apply q.ranks.entire sg
  exact fun _ _ => ⟨fun _ => none,fun _ a _ z b e => (d (q.listed a z b sg e)).elim⟩

end
end Tame.Level

end
