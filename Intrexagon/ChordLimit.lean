module

public import Intrexagon.ChordModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Minor Placed Matrix Filter Topology
noncomputable section

variable {ι : Type} {l : Filter ι} {B X C D U V : Pt} {a b x c d : ℝ}
  {B' X' C' D' U' V' : ι → Pt} {a' b' x' c' d' ε : ι → ℝ}

theorem det_lim (u : Tendsto U' l (𝓝 U)) (v : Tendsto V' l (𝓝 V)) :
    Tendsto (fun n => det (U' n) (V' n)) l (𝓝 (det U V)) :=
  (u.fst_nhds.mul v.snd_nhds).sub (u.snd_nhds.mul v.fst_nhds)

theorem Cross.eventual (h : Cross B X C D b x c d) (ac : a < c) (dir : Inside X C D U)
    (cb : Tendsto B' l (𝓝 B)) (cx : Tendsto X' l (𝓝 X))
    (cc : Tendsto C' l (𝓝 C)) (cd : Tendsto D' l (𝓝 D)) (cu : Tendsto U' l (𝓝 U))
    (ha : Tendsto a' l (𝓝 a)) (hb : Tendsto b' l (𝓝 b)) (hx : Tendsto x' l (𝓝 x))
    (hc : Tendsto c' l (𝓝 c)) (hd : Tendsto d' l (𝓝 d)) (ce : Tendsto ε l (𝓝 0))
    (pos : ∀ᶠ i in l, 0 < ε i) :
    ∀ᶠ i in l, Test (model (B' i) (X' i) (C' i) (D' i) (U' i)
      (a' i) (b' i) (x' i) (c' i) (d' i) (ε i)) := by
  obtain ⟨α,β,pα,pβ,eq⟩ := dir
  have ⟨s₁,s₉⟩ := det_mix eq
  rw [det_turn (D-C)] at s₁ s₉
  have nz := left_ne_zero_of_mul h.first.ne'
  have sq := mul_self_pos.mpr nz
  have first : 0 < f B C D * (-det U (D-C)) := by
    rw [s₁,mul_left_comm]; exact mul_pos pα h.first
  have last : 0 < f B C D * det U (X-C) := by
    rw [s₉,mul_left_comm]; exact mul_pos pβ h.first
  have df := det_lim (cb.sub cc) (cd.sub cc)
  have ds := (det_lim (cx.sub cc) (cd.sub cc)).neg
  have dt := det_lim (cb.sub cc) (cx.sub cc)
  have dq := (df.add ds).sub dt
  have dr := (((hx.mul df).add (hb.mul ds)).sub (hd.mul dt)).sub (hc.mul dq)
  have dl := (det_lim cu (cd.sub cc)).neg
  have dm := (det_lim cu (cb.sub cc)).neg
  have dn := det_lim cu (cx.sub cc)
  have j := ((hc.sub ha).mul df).add (ce.mul (((hd.sub hc).mul dm).sub ((hb.sub hc).mul dl)))
  have k := dt.sub (ce.mul (dn.add dm))
  simp only [zero_mul,add_zero,sub_zero] at j k
  have above : 0 < f B C D * ((c-a)*f B C D) := by
    rw [mul_left_comm]; exact mul_pos (sub_pos.mpr ac) sq
  have keep {z : ℝ} {u : ι → ℝ} (ct : Tendsto u l (𝓝 z)) (p : 0 < f B C D * z) :=
    (ct.const_mul (f B C D)).eventually_const_lt p
  filter_upwards [pos,keep df sq,keep dl first,keep j above,
    keep ds h.first,keep dt h.second,keep dq h.third,keep dr h.above,keep dn last,keep k h.second]
    with i p F L J S T Q R N K
  have scale {z : ℝ} (a : 0 < f B C D * z) : 0 < f B C D * (ε i * z) := by
    rw [mul_left_comm]; exact mul_pos p a
  exact test_expansion (f B C D) (expansion _ _ _ _ _ _ _ _ _ _ _)
    F (scale L) J S T Q R (scale N) K

end
end Tame.Chord

end
