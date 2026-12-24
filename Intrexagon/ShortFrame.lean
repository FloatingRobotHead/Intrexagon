module

public import Intrexagon.KeptPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}
variable {w : ℝ}

structure ShortFrame (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (L a l t r R : ℝ) : Prop where
  tgt : Target J K p L t R
  sur : Survey J K p t m
  frame : PairFrame (Chord.image J K p) L l r R
  lt : l < t
  tr : t < r
  la : L ≤ a
  al : a ≤ l
  active : StraddleF J K p m a r
  left : (∃ d ∈ Ico t r, StraddleB J K p m l d) ∨ SideZero (signal J K p) L t
  noF : ∀ i ∈ Icc L l, ∀ j ∈ Ioo t r, ¬ StraddleF J K p m i j
  noB : ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p m i j

theorem Short.frame (u : Short J K p m L a l t d r R) (v : MoveData J K p t m)
    (z : Target J K p L t R) (ll : L < l) (rr : r < R) :
    ShortFrame J K p m L a l t r R :=
  ⟨z,v.sur,z.pair v.sur v.sp ll (u.lt.trans u.tr) rr,u.lt,u.tr,u.start,u.al,u.f,
    .inl ⟨d,⟨u.td,u.gap⟩,u.b⟩,u.noF,u.noB⟩

theorem UpperShort.frame (u : UpperShort J K p m L a l t r R) (v : MoveData J K p t m)
    (z : Target J K p L t R) (ll : L < l) (lt : l < t) (rr : r < R) :
    ShortFrame J K p m L a l t r R := by
  obtain ⟨⟨la,al⟩,⟨tr,_⟩,f⟩ := u.first.mem
  exact ⟨z,v.sur,z.pair v.sur v.sp ll (lt.trans tr) rr,lt,tr,la,al,f,
    u.high.guard.imp_left (fun b => ⟨t,⟨le_rfl,tr⟩,.inl b⟩),u.first.before,u.noB⟩

variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.ranks :
    TwoRanks J K p (Icc L R) (Ioo l r) (wings L l r R) :=
  q.frame.twoRanks q.tgt.live

theorem ShortFrame.right_rule (mi : i ∈ Ioo l r) (mj : j ∈ Ioc r R) :
    Deficient J K p m j i :=
  q.tgt.guarded_rev q.sur q.la (q.al.trans_lt mi.1) mi.2 mj.1 mj.2 q.active

theorem ShortFrame.center : ordinate J K p t = 0 := by
  rw [ordinate,on_proj q.sur.reg.v.mark]

theorem ShortFrame.right_cover (mi : i ∈ Ioo l r) (e : ordinate J K p i = k)
    (u : Distinguished J K p m k) :
    ∃ w, LeftCover J K.back (-p) (backwards t) m k (backwards w)
        (backwards R) (backwards r) (backwards l) (backwards a) (backwards L) := by
  have b := q.frame.pieces.first mi
  obtain ⟨w,ch⟩ := u.chosen q.sur.reg q.sur.levels.1
    ⟨(sub_lt_iff_lt_add.mpr q.tgt.pl).trans_le b.1,b.2.trans_lt q.tgt.rp⟩ (q.tgt.live _ b) e
  exact ⟨w,q.tgt.back,q.sur.back,u.1,ch.back,
    sub_lt_sub_left q.frame.gap _,sub_le_sub_left q.al _,sub_le_sub_left q.la _,q.active⟩

theorem ShortFrame.right_free (mi : i ∈ Ioo l r) (e : ordinate J K p i = k)
    (u : Distinguished J K p m k) (n : ordinate J K p r ≠ k) :
    CanMoveWing J K p k (Ioo l r) (Ioc r R) := by
  obtain ⟨_,g⟩ := q.right_cover mi e u
  apply (g.off (by rwa [back_ordinate])).unturn
  · rintro x ⟨hx,hy⟩; exact ⟨sub_lt_sub_left hy _,sub_lt_sub_left hx _⟩
  rintro x ⟨hx,hy⟩; exact ⟨sub_le_sub_left hy _,sub_lt_sub_left hx _⟩

end
end Tame.Level

end
