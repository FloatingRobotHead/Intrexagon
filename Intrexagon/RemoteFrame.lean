module

public import Intrexagon.ReverseLevel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

structure Remote (J : Camera) (K : Knot) (p t d h b x e y z : ℝ) : Prop where
  clean : NoTies J K p t
  faithful : Faithful J
  dh : d < h
  hb : h < b
  bp : b < p
  pd : p < d+1
  lower : AtPlane J K p d x e
  upper : AtPlane J K p h x y
  mid : AtPlane J K p b x z
  low : e < z
  high : z < y
  front : ∀ v ∈ Ioo d b, 0 < J.L (ray K p v)

variable {J : Camera} {K : Knot} {p t d h b x e y z a i q u X : ℝ}
  {g : ℝ → ℝ}

theorem Remote.flip (v : Remote J K p t d h b x e y z) :
    Remote (opposite J) K p t d h b x e y z :=
  ⟨v.clean.flip,v.faithful.opposite,v.dh,v.hb,v.bp,v.pd,flip_mark v.lower,flip_mark v.upper,
    flip_mark v.mid,v.low,v.high,v.front⟩

theorem pin_flip (pin : b ∈ pins (signal J K p) t) : b ∈ pins (signal (opposite J) K p) t := by
  rwa [opposite_signal,pins_neg]

theorem left_endpoint (cg : Continuous g) (ai : a < i) (neg : g a ≤ 0) (pos : 0 < g i) :
    ∃ q ∈ Ico a i, g q = 0 ∧ q ∈ pins g t ∧ Plus g q := by
  obtain ⟨v,⟨av,vi⟩,z⟩ := intermediate_value_Icc ai.le cg.continuousOn
    (show (0:ℝ) ∈ Icc (g a) (g i) from ⟨neg,pos.le⟩)
  have ne : v ≠ i := by rintro rfl; exact pos.ne' z
  obtain ⟨q,⟨vq,qi⟩,hq⟩ := edge_left (t := t) cg (vi.lt_of_ne ne) z pos
  exact ⟨q,⟨av.trans vq,qi⟩,hq⟩

theorem right_endpoint (cg : Continuous g) (ai : a < i) (pos : 0 < g a) (neg : g i ≤ 0) :
    ∃ q ∈ Ioc a i, g q = 0 ∧ q ∈ pins g t ∧ Plus g q := by
  obtain ⟨v,⟨av,vi⟩,z⟩ := intermediate_value_Icc' ai.le cg.continuousOn
    (show (0:ℝ) ∈ Icc (g i) (g a) from ⟨neg,pos.le⟩)
  have ne : a ≠ v := by rintro rfl; exact pos.ne' z
  obtain ⟨q,⟨aq,qv⟩,hq⟩ := edge_right (t := t) cg (av.lt_of_ne ne) pos z
  exact ⟨q,⟨aq,qv.trans vi⟩,hq⟩

theorem Remote.before (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (sw : Switch (signal J K p) b 1)
    (di : d < i) (ih : i < h) (neg : signal J K p i < 0) : Minor.HasCertificate K := by
  have gi : 0 < (-(signal J K p)) i := by simpa using neg
  have gh : (-(signal J K p)) h = 0 := by simp [v.upper.level]
  obtain ⟨q,⟨iq,qh⟩,gz,pq,pl⟩ := edge_right (t := t) (continuous_signal J K p).neg ih gi gh
  rw [pins_neg] at pq
  have lt := qh.lt_of_ne fun eq => v.clean.distinct v.mid v.upper v.high.ne pin (eq ▸ pq)
  have dq := di.trans iq
  have qb := lt.trans v.hb
  obtain ⟨X,u,m⟩ : ∃ X u, AtPlane J K p q X u :=
    ⟨_,_,site (by simpa using gz) (v.front q ⟨dq,qb⟩)⟩
  have ne := v.clean.away v.faithful m v.mid pq pin qb
    (by linarith only [dq,v.pd,v.bp])
  obtain ⟨B,Q,_,_,th,td⟩ :=
    v.clean.unit_frame v.mid m v.upper v.lower pin ne.symm v.high.ne v.low.ne'
  exact Before.inscribed dq lt v.hb v.bp v.pd B sw Q ((plus_neg _ _).mp pl)
    th.both.1 td.both.1 v.high v.low

theorem Remote.after (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (sw : Switch (signal J K p) b 1)
    (r : Right (-(signal J K p)) b) (bi : b < i) (ip : i < p)
    (front : ∀ u ∈ Ioo b i, 0 < J.L (ray K p u))
    (pos : 0 < signal J K p i) : Minor.HasCertificate K := by
  obtain ⟨a,⟨ba,ai⟩,n⟩ := r i bi
  obtain ⟨q,⟨aq,qi⟩,zero,pq,plus⟩ := left_endpoint (t := t) (continuous_signal J K p)
    ai (le_of_lt (by simpa using n)) pos
  have bq := ba.trans_le aq
  have qp := qi.trans ip
  obtain ⟨X,u,m⟩ : ∃ X u, AtPlane J K p q X u :=
    ⟨_,_,site zero (front q ⟨bq,qi⟩)⟩
  have ne := v.clean.away v.faithful v.mid m pin pq bq
    (by linarith only [v.dh,v.hb,qp,v.pd])
  obtain ⟨B,Q,_,_,th,td⟩ :=
    v.clean.unit_frame v.mid m v.upper v.lower pin ne v.high.ne v.low.ne'
  apply Minor.HasCertificate.back
  exact After.inscribed (back_order bq) (back_order v.hb) (back_order v.dh)
    (back_lt_neg.mpr v.pd) (neg_lt_back_add.mpr qp) (back_on B) (back_switch sw)
    (back_on Q) (back_plus plus) th.both.2.back td.both.2.back
    v.high v.low

end
end Tame.Level

end
