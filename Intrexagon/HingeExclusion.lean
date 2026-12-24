module

public import Intrexagon.FullGuard

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t a b h d x e z y w : ℝ}

theorem Guard.pin (v : Guard J K p b d x z w) (r : NoTies J K p t)
    (ab : a < b) (bh : b < h) (hd : h < d) (pa : p < a+1)
    (ma : AtPlane J K p a x e) (mh : AtPlane J K p h x y) (ez : e < z) (zy : z < y)
    (l : Left (signal J K p) b) (n : Right (-(signal J K p)) b) :
    b ∈ pins (signal J K p) t ∧ ¬Left (-(signal J K p)) b := by
  have flat := v.flat ab bh hd pa ma mh (ez.trans zy)
  have hit (f : Free J K p h x y) := l.only (t := t) (continuous_signal J K p) v.first.level
    (v.incoming bh hd (by linarith) mh zy flat.2 f)
  rcases r.one_here ma mh (ez.trans zy).ne with lo|hi
  · have near := v.outgoing ab pa ma ez flat.1 lo
    have pin : b ∈ pins (-(signal J K p)) t := by
      refine (n.only (continuous_signal J K p).neg (by simp [v.first.level]) ?_).1
      filter_upwards [near] with i k bi eq
      exact (k bi (by simpa using eq)).neg
    rw [pins_neg] at pin
    exact hit (r.free_here v.first mh zy.ne pin)
  exact hit hi

theorem NoTies.hinge (r : NoTies J K p t) (f : Faithful J) (rules : Rules J K p)
    (absent : ¬ Minor.HasCertificate K)
    (ab : a < b) (bh : b < h) (hd : h < d) (dp : d < p) (pa : p < a+1)
    (ma : AtPlane J K p a x e) (mb : AtPlane J K p b x z) (mh : AtPlane J K p h x y)
    (md : AtPlane J K p d x w) (ez : e < z) (zy : z < y) (wz : w < z)
    (l : Left (signal J K p) b) (n : Right (-(signal J K p)) b)
    (occ : ∃ i ∈ Ioo b d, 0 < signal J K p i)
    (front : ∀ u ∈ Ioo b h, 0 < J.L (ray K p u)) :
    ¬Left (-(signal J K p)) b ∧ ∀ i ∈ Ioo b h, signal J K p i ≤ 0 := by
  have bd := bh.trans hd
  have full : Full (signal J K p) d b :=
    ⟨Or.inr ((plus_neg _ _).mp n.plus),Or.inr ((minus_neg _ _).mpr l.plus)⟩
  have guard : Guard J K p b d x z w :=
    ⟨rules,absent,bd,dp,mb,md,wz,full,by simpa [Brackets] using And.intro (n d bd) occ⟩
  obtain ⟨pin,no⟩ := guard.pin r ab bh hd pa ma mh ez zy l n
  refine ⟨no,?_⟩
  rintro i ⟨bi,ih⟩
  by_contra! pi
  obtain ⟨q,⟨iq,qh⟩,zero,pq,plus⟩ :=
    edge_right (t := t) (continuous_signal J K p) ih pi mh.level
  have lt := qh.lt_of_ne fun eq => r.distinct mb mh zy.ne pin (eq ▸ pq)
  have bq := bi.trans iq
  obtain ⟨X,u,mq⟩ : ∃ X u, AtPlane J K p q X u :=
    ⟨_,_,site zero (front q ⟨bq,lt⟩)⟩
  have ne := r.away f mb mq pin pq bq (by linarith)
  obtain ⟨B,Q,_,_,th,td⟩ := r.unit_frame mb mq mh md pin ne zy.ne wz.ne'
  have sw : Switch (signal J K p) b 1 := switch_pos.mpr (Or.inr ⟨l,n⟩)
  exact absent (Hinge.inscribed bq lt hd dp (by linarith) B sw
    Q plus th.both.1 td.both.2 zy wz)

end
end Tame.Level

end
