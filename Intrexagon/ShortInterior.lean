module

public import Intrexagon.FlatMiddle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {g : ℝ → Strip} {u v : Z}
variable {h : ℝ → ℝ}

def Nonquiet (J : Camera) (K : Knot) (p t k : ℝ) :=
  k = 0 → t ∈ bothSet (signal J K p)

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.weak : WeakMiddle J K p m L l r R := by
  intro i mi
  refine ⟨?_,fun j mj => (q.right_rule mi mj).only⟩
  intro j mj
  rcases lt_trichotomy i t with it|rfl|ti
  · rcases q.left with ⟨d,md,g⟩|z
    · exact (q.tgt.guarded q.sur mj.1 mj.2 mi.1 (it.trans_le md.1)
        (md.2.trans q.frame.right).le g).only
    exact central_hit (z _ ⟨q.frame.left.trans mi.1,it⟩)
  · exact central_hit q.arc.v.zero
  exact q.tgt.only_left mj.1 (mj.2.trans mi.1) (mi.2.trans q.frame.right).le
    (q.noF _ (Ico_subset_Icc_self mj) _ ⟨ti,mi.2⟩)

theorem NearShort.no_center (u : Nonquiet J K p t k) (y : ordinate J K p i = k)
    (mj : j ∈ Icc L l ∪ Icc r R) (b : Bond J K p j i) : t ≠ i := by
  rintro rfl
  have c : CompletePair J K p m j t :=
    Or.inr ⟨Or.inl q.center,by
      rw [q.center,level_zero]
      exact full_of_both (u (y.symm.trans q.center))⟩
  have n := c.hard b q.arc.v
  exact mj.elim (fun x => q.arc.left _ ⟨x.1,x.2.trans_lt q.lt⟩ n)
    (fun x => q.arc.right _ ⟨q.tr.trans_le x.1,x.2⟩ n)

theorem NearShort.coincidence (u : Nonquiet J K p t k) (y : ordinate J K p l = k)
    (e : proj J K p l = proj J K p r) : UpperCut J K p L l t :=
  (((q.distinct.resolve_left (fun n => n e))).resolve_left fun z =>
    z.2 (u (y.symm.trans z.1))).1

theorem NearShort.inward (v : MoveData J K p t m)
    (sg : SignedMiddle J K p m L l r R) (h : FinishMiddle J K p m L l t r R) :
    Inward J K p L l t r R :=
  sg.finish q.weak q.tgt q.sur v.sp v.dust q.frame.left q.lt q.tr q.frame.right h

theorem NearShort.by_nonquiet
    (each : ∀ k ∈ cutLevels J K p l r, Signed m k → Nonquiet J K p t k →
      MiddleLevel J K p m L l r R k) : SignedMiddle J K p m L l r R := by
  apply q.by_levels
  intro k mk sg
  by_cases u : Nonquiet J K p t k
  · exact each k mk sg u
  obtain ⟨rfl,n⟩ := not_imp.mp u
  exact q.central n

end
end Tame.Level

end
