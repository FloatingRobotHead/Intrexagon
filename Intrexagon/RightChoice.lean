module

public import Intrexagon.CentralCuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}

structure MiddleLabels (J : Camera) (K : Knot) (p k L l t r : ℝ)
    (α : Bool) (d : ℝ → Option Bool) : Prop where
  left : OpenRule J K p k (Ioo l t) (Ico L l) α
  late : LateLabels J K p k L l t r d

def RightSafe (J : Camera) (K : Knot) (p k l t r R : ℝ)
    (α : Bool) (d : ℝ → Option Bool) (s : Bool) :=
  ∀ i ∈ Ioo l r, ordinate J K p i = k → Assigned t α d i s →
    (∀ j ∈ Ioc r R, Bond J K p j i → ¬ Access J K p k s j i) ∧
      (Bond J K p r i → ¬ Facing (orients s (level J K p k)) (Ioc r R) r)

theorem Labels.basic (v : Labels J K p k L l t r R α duty) :
    MiddleLabels J K p k L l t r α duty := ⟨v.early.rule,v.late⟩

theorem MiddleLabels.pick (v : MiddleLabels J K p k L l t r α duty)
    (mi : i ∈ Ioo l r) (n : t ≠ i) (e : ordinate J K p i = k) :
    ∃ s, Assigned t α duty i s := by
  rcases n.lt_or_gt with ti|it
  · obtain ⟨s,h,_⟩ := v.late.marked i ⟨ti,mi.2⟩ e
    exact ⟨s,.inr ⟨ti,h.self_of_nhds⟩⟩
  exact ⟨α,.inl ⟨it,rfl⟩⟩

theorem MiddleLabels.rule (v : MiddleLabels J K p k L l t r α duty)
    (mi : i ∈ Ioo l r) (e : ordinate J K p i = k) (u : Assigned t α duty i s)
    (mj : j ∈ Ico L l) (b : Bond J K p j i) : ¬ Access J K p k s j i := by
  rcases u with ⟨it,rfl⟩|⟨ti,h⟩
  · exact v.left _ ⟨mi.1,it⟩ _ mj b e
  exact (v.late.get ⟨ti,mi.2⟩ e h).2.2 _ (Ico_subset_Icc_self mj) b

theorem Flat.no_admission (v : Flat h i) (s : Bool) : ¬ Plus (orients s h) i := by
  cases s
  · exact (flat_iff.mp v.neg).1
  exact (flat_iff.mp v).1

theorem full_start (z : Full h a r) (e : h r = 0) (b : r ∉ bothSet h)
    (v : Plus (orients s h) r) : Plus (orients s h) a := by
  cases s
  · exact z.2.resolve_right fun p => b ⟨e,(minus_neg h r).mp p,(plus_neg h r).mp v⟩
  exact z.1.resolve_right fun p => b ⟨e,v,p⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.common_full (eq : proj J K p l = proj J K p r)
    (full : Full (level J K p k) a r) (v : Labels J K p k L l t r R α duty)
    (s : Bool) : RightSafe J K p k l t r R α duty s := by
  intro i mi e u
  refine ⟨fun j mj b => q.full_rule full (v.seen mi e u) _ mi _ mj b e,?_⟩
  intro b f
  have z := full_start full (q.active.bond.high.level_iff.mpr q.eq)
    (q.no_both v mi b u f) f.plus
  have ai : Bond J K p a i :=
    ⟨q.active.bond.low,b.high,q.active.bond.same.trans b.same,q.active.bond.lt.trans b.lt⟩
  rcases u with ⟨it,rfl⟩|⟨ti,h⟩
  · rcases q.al.eq_or_lt with al|al
    · subst a
      exact ai.lt.not_ge ((q.upper eq).top _ ⟨mi.1,it.le⟩
        (ai.same.symm.trans (q.upper eq).bond.same.symm)).le
    exact v.early.rule _ ⟨mi.1,it⟩ _ ⟨q.la,al⟩ ai e (.inl z)
  exact (v.late.get ⟨ti,mi.2⟩ e h).2.2 _ ⟨q.la,q.al⟩ ai (.inl z)

theorem AtRight.common_nonfull (eq : proj J K p l = proj J K p r)
    (no : ¬ Full (level J K p k) a r) (d : LateLabels J K p k L l t r duty) :
    ∃ α, MiddleLabels J K p k L l t r α duty ∧ ∀ s, RightSafe J K p k l t r R α duty s := by
  obtain ⟨α,av,_,quiet,rule,_⟩ := q.nonfull no
  have flat := q.flat_mate eq quiet
  have pos := av.resolve_right fun n => flat.no_admission (!α)
    (by simpa only [orients_not,plus_neg] using n)
  have w := (q.recurs eq α).1 a ⟨q.la,q.al.trans_lt q.lt⟩ pos _ q.lt
  refine ⟨α,⟨q.early_rule eq w,d⟩,?_⟩
  intro s i mi e u
  refine ⟨?_,fun _ f => flat.no_admission s f.plus⟩
  intro j mj b z
  by_cases h : s = α
  · subst s
    exact rule i mi j mj b e z
  obtain ⟨ti,y⟩ := u.resolve_left fun u => h u.2
  have eq' : (!s) = α := by revert h; cases s <;> cases α <;> decide
  have seen := (d.get ⟨ti,mi.2⟩ e y).2.1
  have departure := q.last_departure mi mj b e seen (eq'.symm ▸ av) z
  have hit := (q.recurs eq s).2 j ⟨q.tr.trans mj.1,mj.2⟩ departure _ q.tr
  exact q.center_rule eq hit i ⟨ti,mi.2⟩ j mj b e z

theorem AtRight.common_labels (eq : proj J K p l = proj J K p r) :
    ∃ α d, MiddleLabels J K p k L l t r α d ∧ ∀ s, RightSafe J K p k l t r R α d s := by
  obtain ⟨d,u⟩ := q.labels
  by_cases h : Full (level J K p k) a r
  · obtain ⟨α,g⟩ := q.guide q.dist
    exact ⟨α,d,⟨g.rule,u⟩,q.common_full eq h ⟨g,u⟩⟩
  obtain ⟨α,v,z⟩ := q.common_nonfull eq h u
  exact ⟨α,d,v,z⟩

end
end Tame.Level

end
