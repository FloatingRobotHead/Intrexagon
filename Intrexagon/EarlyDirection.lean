module

public import Intrexagon.EarlyHinge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem initial_positive (c : Continuous h) (z : 0 < h l) (lr : l < r) :
    Initial h l r := by
  have pos (j) (lj : l < j) : ∃ x ∈ Ioo l j, 0 < h x :=
    ((show ∀ᶠ x in 𝓝[>] l, x ∈ Ioo l j from Ioo_mem_nhdsGT lj).and
      (((c.tendsto l).eventually (lt_mem_nhds z)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x,m,y⟩ := pos r lr
  exact ⟨⟨x,m,y.ne'⟩,fun j mj _ => pos _ mj.1⟩

theorem initial_toward (live : front J K p l) (e : ordinate J K p l ≠ k)
    (lr : l < r) :
    ∃ s, Initial (orients s (level J K p k)) l r ∧
      ∀ j i, Access J K p k s j i → Allowed (level J K p k) j i (ordinate J K p l - k) := by
  have c := continuous_signal (layer J k) K p
  have a := (near_ordinate (k := k) live).self_of_nhds
  rcases e.lt_or_gt with n|n
  · exact ⟨false,initial_positive c.neg (neg_pos.mpr (a.2.mpr n)) lr,
      fun _ _ h => .inr ⟨sub_neg.mpr n,h⟩⟩
  exact ⟨true,initial_positive c (a.1.mpr n) lr,fun _ _ h => .inl ⟨sub_pos.mpr n,h⟩⟩

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.initial_rule (u : Distinguished J K p m k) (md : d ∈ Ico t r)
    (g : StraddleB J K p m l d) (y : ordinate J K p l = k)
    (init : Initial (orients s (level J K p k)) l d)
    (av : Far (orients s (level J K p k)) d l) :
    EarlyGuide J K p k L l t r R s := by
  refine ⟨?_,extend_initial init md.2.le,q.hinge u md g init⟩
  intro i mi j mj b e a
  have z := q.tgt.interlace mj.1 mj.2 mi.1 (mi.2.trans_le md.1) (md.2.trans q.frame.right).le
    b g.bond
  have w : Shared J K p j l i d k m :=
    ⟨z,u.1,y,e,u.chosen q.sur.reg q.sur.levels.1
      ⟨(sub_lt_iff_lt_add.mpr q.tgt.pl).trans q.frame.left,
        (q.frame.gap.trans q.frame.right).trans q.tgt.rp⟩ g.bond.high y⟩
  exact q.sur.absent (w.initial init av a)

theorem NearShort.guide (u : Distinguished J K p m k) :
    ∃ s, EarlyGuide J K p k L l t r R s := by
  have live := q.tgt.live l q.frame.cuts.1
  rcases q.before with ⟨d,md,g⟩|z
  · by_cases e : ordinate J K p l = k
    · rcases g.act e u.1 with h|h
      · exact ⟨true,q.initial_rule u md g e h.1 h.2⟩
      exact ⟨false,q.initial_rule u md g e h.1 h.2⟩
    obtain ⟨s,v,w⟩ := initial_toward live e q.frame.gap
    refine ⟨s,?_,v,fun _ _ _ _ _ _ h => (e h).elim⟩
    intro i mi j mj b h a
    exact toward_other q.sur q.tgt ⟨q.lt.trans_le md.1,g⟩ (md.2.trans q.frame.right).le
      (Ico_subset_Icc_self mj) ⟨mi.1,mi.2.trans_le md.1⟩ b u.1 h e (w _ _ a)
  obtain ⟨s,init⟩ : ∃ s, Initial (orients s (level J K p k)) l r := by
    rcases initial_choice (q.gap (k := k) q.lt q.tr) with a|a
    · exact ⟨true,a⟩
    exact ⟨false,a⟩
  have zero (x) (m : x ∈ Ico L t) (h : ordinate J K p x = k) : k = 0 := by
    rw [← h]
    change alt J K p x * signal J K p x = 0
    rw [(z _ m).self_of_nhds,mul_zero]
  refine ⟨s,?_,init,?_⟩
  · intro i mi j mj _ h
    have im : i ∈ Ico L t := ⟨(q.frame.left.trans mi.1).le,mi.2⟩
    rw [zero i im h]
    exact flat_denies (by rw [level_zero]; exact z _ ⟨mj.1,mj.2.trans q.lt⟩)
      (by rw [level_zero]; exact z _ im)
  intro i mi j mj _ _ y w _
  have m : l ∈ Ico L t := ⟨q.frame.left.le,q.lt⟩
  rw [zero l m y,level_zero] at w
  cases s
  · exact (flat_iff.mp (z l m).neg).1 w.plus
  exact (flat_iff.mp (z l m)).1 w.plus

end
end Tame.Level

end
