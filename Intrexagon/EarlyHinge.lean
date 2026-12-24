module

public import Intrexagon.ShortInterior

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def HingeFree (J : Camera) (K : Knot) (p k L l t r R : ℝ) (s : Bool) :=
  ∀ i ∈ Ioo l t, ∀ j ∈ wings L l r R,
    Bond J K p l i → Bond J K p j l → ordinate J K p l = k →
      Left (orients s (level J K p k)) l →
      Right (orients (!s) (level J K p k)) l → False

structure EarlyGuide (J : Camera) (K : Knot) (p k L l t r R : ℝ) (s : Bool) : Prop where
  rule : OpenRule J K p k (Ioo l t) (Ico L l) s
  start : Initial (orients s (level J K p k)) l r
  clear : HingeFree J K p k L l t r R s

theorem different_gap (z : Right (orients (!s) h) l) (li : l < i) :
    NonflatGap (orients s h) l i := by
  obtain ⟨x,m,p⟩ := z i li
  rw [orients_not,Pi.neg_apply,neg_pos] at p
  exact ⟨x,m,p.ne⟩

theorem departures_full (a : Left (orients s h) l) (b : Right (orients (!s) h) l) :
    Full h j l := by
  have z := a.plus
  have w := b.plus
  cases s <;> simp [orients] at z w
  · exact ⟨Or.inr z,Or.inr ((minus_neg _ _).mpr w)⟩
  exact ⟨Or.inr w,Or.inr ((minus_neg _ _).mpr z)⟩

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.hinge (u : Distinguished J K p m k) (md : d ∈ Ico t r)
    (g : StraddleB J K p m l d) (init : Initial (orients s (level J K p k)) l d) :
    HingeFree J K p k L l t r R s := by
  intro i mi j mj f b y left right
  rcases mj with h|h
  case inr =>
    exact q.noB l ⟨le_rfl,q.lt⟩ j (Ioc_subset_Icc_self h)
      (b.act y u.1 (active_of_full (departures_full left right) (q.gap q.lt (q.tr.trans h.1))))
  obtain ⟨w,ch⟩ := u.chosen q.sur.reg q.sur.levels.1
    ⟨(sub_lt_iff_lt_add.mpr q.tgt.pl).trans q.frame.left,
      (q.frame.gap.trans q.frame.right).trans q.tgt.rp⟩ b.high y
  have id' := mi.2.trans_le md.1
  have dr := md.2.trans q.frame.right
  have pa : p < j+1 := q.tgt.pl.trans_le (by gcongr; exact h.1)
  have ma := b.low.mark (b.on.trans y)
  have mh := f.high.mark (f.on.symm.trans y)
  have md' := g.bond.low.mark (g.bond.on.trans y)
  rw [b.same] at ma
  rw [← f.same] at mh
  rw [g.bond.same] at md'
  have ld := q.lt.trans_le md.1
  have bound := ch.hinge_side q.sur.absent h.2 mi.1 id' (dr.trans q.tgt.rp) pa ma
    (b.high.mark y) mh md' b.lt f.lt g.bond.lt left right
    (init.2 d ⟨ld,le_rfl⟩ init.1) (fun _ m => q.tgt.live _
      ⟨(q.frame.left.trans m.1).le,(m.2.trans (id'.trans dr)).le⟩)
  obtain ⟨x,mx,pos⟩ := init.2 i ⟨mi.1,id'.le⟩ (different_gap right mi.1)
  exact pos.not_ge (bound.2 x mx)

end
end Tame.Level

end
