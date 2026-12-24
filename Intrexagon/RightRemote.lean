module

public import Intrexagon.FullDirection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b i k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}

theorem Restricted.no_seen (z : Restricted h a i r R)
    (u : Facing (orients s h) (Ioc r R) r)
    (v : Seen h s a i) (rr : r < R) : False := by
  cases s with
  | true =>
    obtain ⟨x,⟨m,p⟩,xr⟩ := (u.and_eventually (Iio_mem_nhds rr)).exists
    exact p.not_ge (z.2.2.1 x ⟨m.1,xr⟩)
  | false =>
    obtain ⟨x,m,p⟩ := v
    exact ((neg_pos.mp p).not_ge (z.2.2.2 x m))

theorem Restricted.no_seen_neg (z : Restricted (-h) a i r R)
    (u : Facing (orients s h) (Ioc r R) r)
    (v : Seen h s a i) (rr : r < R) : False := by
  cases s with
  | false => exact Restricted.no_seen (s := true) z u v rr
  | true =>
    have e : orients false (-h) = orients true h := by simp [orients]
    unfold Seen at v
    rw [← e] at u v
    exact Restricted.no_seen z u v rr

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.remote (mi : i ∈ Ioo l r) (b : Bond J K p r i)
    (both : r ∈ bothSet (level J K p k))
    (u : Facing (orients s (level J K p k)) (Ioc r R) r)
    (v : Seen (level J K p k) s l i) : False := by
  obtain ⟨w,ch⟩ := q.chosen
  have f := q.active.bond
  have ma := f.low.mark (f.on.trans q.eq)
  have mh := b.high.mark (b.on.symm.trans q.eq)
  rw [f.same] at ma
  rw [← b.same] at mh
  have h : Remote (layer J k) K p w a i r (proj J K p r).1 (alt J K p a)
      (alt J K p i) (alt J K p r) :=
    ⟨ch.clean,ch.faithful,q.al.trans_lt mi.1,mi.2,q.frame.right.trans q.tgt.rp,
      q.tgt.pl.trans_le (by gcongr; exact q.la),ma,mh,b.low.mark q.eq,f.lt,b.lt,
      fun _ m => q.tgt.live _ ⟨q.la.trans m.1.le,(m.2.trans q.frame.right).le⟩⟩
  have z := h.conclusion both ch.flat q.frame.right q.tgt.rp.le
    (fun _ m => q.tgt.live _ ⟨(q.frame.left.trans (q.frame.gap.trans m.1)).le,m.2.le⟩) q.sur.absent
  exact z.elim (fun y => Restricted.no_seen y u (v.widen q.al le_rfl) q.frame.right)
    (fun y => Restricted.no_seen_neg y u (v.widen q.al le_rfl) q.frame.right)

theorem AtRight.no_both (v : Labels J K p k L l t r R α duty)
    (mi : i ∈ Ioo l r) (b : Bond J K p r i) (u : Assigned t α duty i s)
    (z : Facing (orients s (level J K p k)) (Ioc r R) r) :
    r ∉ bothSet (level J K p k) := by
  have seen := q.before_hit v mi (left_mem_Icc.mpr q.frame.right.le) b
    (b.on.symm.trans q.eq) u (.inl z.plus)
  exact fun h => q.remote mi b h z seen

end
end Tame.Level

end
