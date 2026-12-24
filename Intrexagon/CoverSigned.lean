module

public import Intrexagon.CoverReport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i k x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}
variable {h : ℝ → ℝ} {w : ℝ}

theorem Guards.plan (g : Guards J K p m L a l t d r R) (rd : r ≤ d)
    (v : Survey J K p t m) (tgt : Target J K p L t R)
    (h : PairFrame (Chord.image J K p) L l r R) (u : Distinguished J K p m k) :
    MiddlePlan J K p k L l r R := by
  by_cases meet : ∃ i ∈ Ioo l r, ordinate J K p i = k
  · obtain ⟨i,mi,y⟩ := meet
    have b := h.pieces.first mi
    obtain ⟨w,ch⟩ := u.chosen v.reg v.levels.1
      ⟨(sub_lt_iff_lt_add.mpr tgt.pl).trans_le b.1,b.2.trans_lt tgt.rp⟩ (tgt.live _ b) y
    have left : LeftCover J K p t m k w L l r d R :=
      ⟨tgt,v,u.1,ch,h.gap,rd,g.dr,g.b⟩
    have right : LeftCover J K.back (-p) (backwards t) m k (backwards w)
        (backwards R) (backwards r) (backwards l) (backwards a) (backwards L) :=
      ⟨tgt.back,v.back,u.1,ch.back,sub_lt_sub_left h.gap _,
        sub_le_sub_left g.al _,sub_le_sub_left g.start _,g.f⟩
    exact left.report.choose right.report.right h tgt.live ch
  exact ⟨fun _ => none,fun i mi _ _ _ e => (meet ⟨i,mi,e⟩).elim⟩

theorem Covered.signed (q : Covered J K p m L l t r R)
    (v : MoveData J K p t m) (z : Target J K p L t R) (ll : L < l) (rr : r < R) :
    SignedMiddle J K p m L l r R := by
  have a := q.missing z v.sur
  obtain ⟨b,d,g,rd⟩ := q
  have h := z.pair v.sur v.sp ll (g.lt.trans g.tr) rr
  exact h.coordinated z.live a fun _ u => g.plan rd v.sur z h u

theorem Covered.finish (q : Covered J K p m L l t r R)
    (v : MoveData J K p t m) (z : Target J K p L t R) (ll : L < l) (rr : r < R)
    (h : FinishMiddle J K p m L l t r R) : Inward J K p L l t r R := by
  have sg := q.signed v z ll rr
  have y := (q.missing z v.sur).weak
  obtain ⟨_,_,g,_⟩ := q
  exact sg.finish y z v.sur v.sp v.dust ll g.lt g.tr rr h

theorem Covered.same_kind (q : Covered J K p m L l t r R)
    (v : MoveData J K p t m) (z : Target J K p L t R) (ll : L < l) (rr : r < R)
    (e : m = .plane → (ordinate J K p l = 0 ↔ ordinate J K p r = 0)) :
    Inward J K p L l t r R := by
  apply q.finish v z ll rr
  intro a
  subst m
  by_cases x : ordinate J K p l = 0
  · exact FinishMiddle.on_line x ((e rfl).mp x) rfl
  exact q.ordinary x (mt (e rfl).mpr x) rfl

end
end Tame.Level

end
