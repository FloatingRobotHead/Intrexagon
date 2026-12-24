module

public import Intrexagon.SignTail

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem Access.unturn (h : Access J K.back (-p) k s (backwards i) (backwards j)) :
    Access J K p k s i j := by
  simpa only [back_twice,neg_neg,back_back] using h.back

theorem turned_full (h : Full (level J K p k) i j) :
    Full (level J K.back (-p) k) (backwards i) (backwards j) :=
  ⟨Access.back (s := true) h.1,Access.back (s := false) h.2⟩

theorem Seen.turn (z : Seen (level J K p k) s i j) :
    Seen (level J K.back (-p) k) s (backwards j) (backwards i) := by
  obtain ⟨x,m,p⟩ := z
  exact ⟨backwards x,⟨sub_lt_sub_left m.2 _,sub_lt_sub_left m.1 _⟩,by rwa [oriented_back]⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.reverse_guard :
    ∃ w, LeftCover J K.back (-p) (backwards t) m k w
        (backwards R) (backwards r) (backwards l) (backwards a) (backwards L) := by
  obtain ⟨w,v⟩ := q.chosen
  exact ⟨backwards w,q.tgt.back,q.sur.back,q.dist.1,v.back,
    sub_lt_sub_left q.frame.gap _,sub_le_sub_left q.al _,sub_le_sub_left q.la _,q.active⟩

theorem AtRight.full_rule (v : Full (level J K p k) a r)
    (z : Seen (level J K p k) s l r) :
    OpenRule J K p k (Ioo l r) (Ioc r R) s := by
  obtain ⟨w,g⟩ := q.reverse_guard
  have y : ordinate J K.back (-p) (backwards r) = k := (back_ordinate _ _ _ _).trans q.eq
  apply (g.full_rule (s := s) y (turned_full v) (z.widen q.al le_rfl).turn).unturn
  · rintro i ⟨li,ir⟩
    exact ⟨sub_lt_sub_left ir _,sub_lt_sub_left (q.al.trans_lt li) _⟩
  rintro j ⟨rj,jr⟩
  exact g.extend ⟨sub_le_sub_left jr _,sub_lt_sub_left rj _⟩

theorem AtRight.nonfull (n : ¬ Full (level J K p k) a r) :
    ∃ s, Access J K p k s a r ∧ ¬ Plus (orients s (level J K p k)) r ∧
      (∀ b, ¬ Facing (orients b (level J K p k)) (Ioo l r) r) ∧
      OpenRule J K p k (Ioo l r) (Ioc r R) s ∧
      WingPlan J K p k l r (Ioc r R) s := by
  obtain ⟨w,g⟩ := q.reverse_guard
  have y : ordinate J K.back (-p) (backwards r) = k := (back_ordinate _ _ _ _).trans q.eq
  have no : ¬ Full (level J K.back (-p) k) (backwards a) (backwards r) :=
    fun h => n ⟨Access.unturn (s := true) h.1,Access.unturn (s := false) h.2⟩
  obtain ⟨s,h,u,v⟩ := active_side (g.active.act y g.signed) no
  have av : Access J K p k s a r := Access.unturn u
  have nz : ¬ Plus (orients s (level J K p k)) r := fun a0 => v (plus_turn a0)
  have turn0 : MapsTo backwards (Ioo l r) (Ioo (backwards r) (backwards l)) := by
    rintro i ⟨li,ir⟩
    exact ⟨sub_lt_sub_left ir _,sub_lt_sub_left li _⟩
  have flat (b) : ¬ Facing (orients b (level J K p k)) (Ioo l r) r :=
    fun z => Initial.quiet_right h v _ (z.turn turn0)
  have rule : OpenRule J K p k (Ioo a r) (Ioc r R) s := by
    intro i mi j mj b e z
    have x := g.ordered (show backwards i ∈ Ioo (backwards r) (backwards a) from
      ⟨sub_lt_sub_left mi.2 _,sub_lt_sub_left mi.1 _⟩)
      (g.extend ⟨sub_le_sub_left mj.2 _,sub_lt_sub_left mj.1 _⟩)
    have lk := g.active.bond.link b.back x y ((back_ordinate _ _ _ _).trans e)
    exact g.survey.absent (g.anchor.initial_guard lk h u z.back)
  have o := rule.shrink (Ioo_subset_Ioo q.al le_rfl) Subset.rfl
  refine ⟨s,av,nz,flat,o,?_⟩
  intro i mi j mj b e
  by_contra fail
  obtain ⟨x,mx,out,c,z⟩ := o.low mi mj b e fail
  rcases middle_boundary mx out with a0|a0
  · subst x
    have z' : Minus (orients s (level J K p k)) l := by
      simpa only [orients_not,plus_neg] using z.plus
    rcases q.al.eq_or_lt with ea|al
    · subst l
      apply n
      have b0 : Access J K p k (!s) a r := Or.inl z.plus
      cases s
      · exact ⟨b0,av⟩
      exact ⟨av,b0⟩
    exact rule _ ⟨al,q.frame.gap⟩ _ mj c (c.on.symm.trans (b.on.trans e)) (Or.inr z')
  obtain rfl := mem_singleton_iff.mp a0
  exact flat _ z

end
end Tame.Level

end
