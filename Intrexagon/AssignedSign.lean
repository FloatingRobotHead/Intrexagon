module

public import Intrexagon.AtRight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

def Assigned (t : ℝ) (α : Bool) (d : ℝ → Option Bool) (i : ℝ) (s : Bool) :=
  (i < t ∧ s = α) ∨ (t < i ∧ d i = some s)

structure Labels (J : Camera) (K : Knot) (p k L l t r R : ℝ)
    (α : Bool) (d : ℝ → Option Bool) : Prop where
  early : EarlyGuide J K p k L l t r R α
  late : LateLabels J K p k L l t r d

theorem Assigned.unique (u : Assigned t α duty i s) (v : Assigned t α duty i θ) : s = θ := by
  rcases u with ⟨a,rfl⟩|⟨a,e⟩ <;> rcases v with ⟨b,rfl⟩|⟨b,g⟩
  · rfl
  · exact (a.not_gt b).elim
  · exact (a.not_gt b).elim
  exact Option.some.inj (e.symm.trans g)

theorem Labels.seen (v : Labels J K p k L l t r R α duty)
    (mi : i ∈ Ioo l r) (e : ordinate J K p i = k)
    (a : Assigned t α duty i s) : Seen (level J K p k) s l r := by
  rcases a with ⟨_,rfl⟩|⟨h,y⟩
  · exact v.early.seen
  exact (v.late.get ⟨h,mi.2⟩ e y).2.1.widen le_rfl mi.2.le

theorem continue_initial (u : Initial h l r) (li : l < i)
    (eq : h i = 0) (z : ¬ ∃ x ∈ Ioo l i, 0 < h x)
    (gap : NonflatGap h i r) : Initial h i r := by
  refine ⟨gap,?_⟩
  rintro a ⟨ia,ar⟩ ⟨b,⟨ib,ba⟩,n⟩
  obtain ⟨x,⟨lx,xa⟩,p⟩ := u.2 a ⟨li.trans ia,ar⟩ ⟨b,⟨li.trans ib,ba⟩,n⟩
  have ix : i < x := by
    rcases lt_trichotomy i x with g|rfl|g
    · exact g
    · exact (p.ne' eq).elim
    exact (z ⟨x,⟨lx,g⟩,p⟩).elim
  exact ⟨x,⟨ix,xa⟩,p⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.before_hit (v : Labels J K p k L l t r R α duty)
    (mi : i ∈ Ioo l r) (mj : j ∈ Icc r R) (b : Bond J K p j i)
    (e : ordinate J K p i = k) (a0 : Assigned t α duty i s) (z : Access J K p k s j i) :
    Seen (level J K p k) s l i := by
  rcases a0 with ⟨it,rfl⟩|⟨ti,h⟩
  · by_contra n
    have zero := (orients_zero s (level J K p k) i).mpr (b.high.level_iff.mpr e)
    obtain ⟨x,mx,nx⟩ := q.gap (k := k) it q.tr
    have init := continue_initial v.early.start mi.1 zero n
      ⟨x,mx,mt (orients_zero _ _ _).mp nx⟩
    exact q.noB _ ⟨mi.1.le,it⟩ _ mj (force_back init mj.1 q.dist.1 b e z)
  exact (v.late.get ⟨ti,mi.2⟩ e h).2.1

end
end Tame.Level

end
