module

public import Intrexagon.OnLevel
public import Intrexagon.SplitTrack
public import Intrexagon.LevelHinge
public import Intrexagon.LevelAfter
public import Intrexagon.LevelBefore
public import Intrexagon.LevelPeak

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Minor Placed
noncomputable section

variable {J : Camera} {K : Knot} {p b h d q z u y e : ℝ}

private theorem line_at_switch (z u : ℝ) {x : ℕ → ℝ} {c : ℝ}
    (h : Tendsto x atTop (𝓝 c)) (e : c = 0) :
    Tendsto (fun i => interp (x i) u z) atTop (𝓝 z) := by
  subst c
  simpa [interp] using ((h.const_sub 1).mul_const z).add (h.mul_const u)

theorem Hinge.inscribed (b_q : b < q) (q_h : q < h) (h_d : h < d) (d_p : d < p) (p_b : p < b+1)
    (hb : AtPlane J K p b 0 z) (sw : Switch (signal J K p) b (1))
    (hq : AtPlane J K p q 1 u) (plus : Plus (signal J K p) q)
    (ht : Moves J K p h 0 y (-1)) (dl : Moves J K p d 0 e (1))
    (high : z < y) (low : e < z) : Minor.HasCertificate K := by
  obtain ⟨w,r,⟨cw,pw⟩,⟨cr,pr⟩,⟨L⟩,⟨T⟩⟩ := dl.pair ht
  have test := Hinge.tests (sub_pos.mpr high) (sub_pos.mpr low)
    (T.height.sub (line_at_switch z u (cr.neg.mul cw) (by simp)))
    ((line_at_switch z u cw rfl).sub L.height) cr cw pr pw
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,
    T.time.eventually_const_lt q_h,
    T.time.eventually_lt L.time h_d,
    L.time.eventually_lt_const d_p] with i check o₂ o₃ o₄
  have ri := pr i
  have wi := pw i
  obtain ⟨k,hk,B,C,bc⟩ := Track.double (a := u) (b := z) (dz := 0) (v := r i*w i) (w := -2*w i) hb sw
    (by positivity) (by simp only [one_mul,neg_mul,neg_lt_zero]; positivity)
    (by simp [interp])
  obtain ⟨Q⟩ := Track.relative (a := u) (b := z) (dz := 0) hq (plus.can (v := 2) (by positivity)) hk rfl (by simp [interp])
  obtain ⟨T⟩ := Track.relative (a := u) (b := z) (dx := -r i*w i)
    (T.mark i) (Can.zero _ _) hk (by simp [neg_mul]) rfl
  obtain ⟨L⟩ := Track.relative (a := u) (b := z) (dx := w i)
    (L.mark i) (Can.zero _ _) hk (by simp) (neg_sub ..).symm
  let P := Track.viewer K p J z u k
  exact B.finish C Q T L P bc (C.earlier Q b_q) (Q.earlier T o₂)
    (T.earlier L o₃) (L.earlier P o₄) p_b check

theorem After.inscribed (q_b : q < b) (b_h : b < h) (h_d : h < d) (d_p : d < p) (p_q : p < q+1)
    (hb : AtPlane J K p b 0 z) (sw : Switch (signal J K p) b (-1))
    (hq : AtPlane J K p q 1 u) (plus : Plus (signal J K p) q)
    (ht : Moves J K p h 0 y (1)) (dl : Moves J K p d 0 e (1))
    (high : z < y) (low : e < z) : Minor.HasCertificate K := by
  obtain ⟨w,r,⟨cw,pw⟩,⟨cr,pr⟩,⟨T⟩,⟨L⟩⟩ := ht.pair dl
  have test := After.tests (sub_pos.mpr high) (sub_pos.mpr low)
    (T.height.sub (line_at_switch z u cw rfl))
    ((line_at_switch z u (cr.mul cw) (by simp)).sub L.height) cr cw pr pw
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,
    T.time.eventually_const_lt b_h,
    T.time.eventually_lt L.time h_d,
    L.time.eventually_lt_const d_p] with i check o₂ o₃ o₄
  have ri := pr i
  have wi := pw i
  obtain ⟨k,hk,B,C,bc⟩ := Track.double (a := u) (b := z) (dz := 0) (v := -2*r i*w i) (w := 1) hb sw
    (by simp only [neg_mul,one_mul,neg_neg]; positivity) (by norm_num)
    (by simp [interp])
  obtain ⟨Q⟩ := Track.relative (a := u) (b := z) (dz := 0) hq (plus.can (v := 1) (by positivity)) hk rfl (by simp [interp])
  obtain ⟨T⟩ := Track.relative (a := u) (b := z) (dx := w i)
    (T.mark i) (Can.zero _ _) hk (by simp) rfl
  obtain ⟨L⟩ := Track.relative (a := u) (b := z) (dx := r i*w i)
    (L.mark i) (Can.zero _ _) hk (by simp) (neg_sub ..).symm
  let P := Track.viewer K p J z u k
  exact B.finish C T L P Q.next bc (C.earlier T o₂) (T.earlier L o₃)
    (L.earlier P o₄) (P.earlier Q.next p_q) (add_lt_add_left q_b 1) check

theorem Before.inscribed (d_q : d < q) (q_h : q < h) (h_b : h < b) (b_p : b < p) (p_d : p < d+1)
    (hb : AtPlane J K p b 0 z) (sw : Switch (signal J K p) b (1))
    (hq : AtPlane J K p q 1 u) (minus : Minus (signal J K p) q)
    (ht : Moves J K p h 0 y (-1)) (dl : Moves J K p d 0 e (-1))
    (high : z < y) (low : e < z) : Minor.HasCertificate K := by
  obtain ⟨w,r,⟨cw,pw⟩,⟨cr,pr⟩,⟨T⟩,⟨L⟩⟩ := ht.pair dl
  have test := Before.tests (sub_pos.mpr high) (sub_pos.mpr low)
    (T.height.sub (line_at_switch z u cw.neg (by simp)))
    ((line_at_switch z u (cr.neg.mul cw) (by simp)).sub L.height) cr cw pr pw
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,
    L.time.eventually_lt_const d_q,
    T.time.eventually_const_lt q_h,
    T.time.eventually_lt_const h_b,
    (L.time.add_const 1).eventually_const_lt p_d] with i check o₁ o₂ o₃ o₅
  obtain ⟨k,hk,B,C,bc⟩ := Track.double (a := u) (b := z) (dz := 0) (v := 1) (w := -1) hb sw
    (by norm_num) (by norm_num)
    (by simp [interp])
  obtain ⟨Q⟩ := Track.relative (a := u) (b := z) (dz := 0) hq (minus.can (v := -1) (by norm_num)) hk rfl (by simp [interp])
  obtain ⟨T⟩ := Track.relative (a := u) (b := z) (dx := -w i)
    (T.mark i) (Can.zero _ _) hk (by simp) rfl
  obtain ⟨L⟩ := Track.relative (a := u) (b := z) (dx := -r i*w i)
    (L.mark i) (Can.zero _ _) hk (by simp [neg_mul]) (neg_sub ..).symm
  let P := Track.viewer K p J z u k
  exact L.finish Q T B C P (L.earlier Q o₁) (Q.earlier T o₂) (T.earlier B o₃)
    bc (C.earlier P b_p) o₅ check

theorem Peak.inscribed (d_b : d < b) (b_q : b < q) (q_h : q < h) (h_p : h < p) (p_d : p < d+1)
    (hb : AtPlane J K p b 0 z) (sw : Switch (signal J K p) b (1))
    (hq : AtPlane J K p q 1 u) (plus : Plus (signal J K p) q)
    (ht : Moves J K p h 0 y (-1)) (dl : Moves J K p d 0 e (1))
    (high : y < z) (low : e < y) : Minor.HasCertificate K := by
  obtain ⟨w,r,⟨cw,pw⟩,⟨cr,pr⟩,⟨T⟩,⟨L⟩⟩ := ht.pair dl
  have test := Peak.tests (sub_pos.mpr high) (sub_lt_sub_left low z)
    ((line_at_switch z u cw.neg (by simp)).sub T.height)
    ((line_at_switch z u (cr.mul cw) (by simp)).sub L.height) cr cw pr pw
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,
    L.time.eventually_lt_const d_b,
    T.time.eventually_const_lt q_h,
    T.time.eventually_lt_const h_p,
    (L.time.add_const 1).eventually_const_lt p_d] with i check o₁ o₃ o₄ o₅
  obtain ⟨k,hk,B,C,bc⟩ := Track.double (a := u) (b := z) (dz := 0) (v := 1) (w := -1) hb sw
    (by norm_num) (by norm_num)
    (by simp [interp])
  obtain ⟨Q⟩ := Track.relative (a := u) (b := z) (dz := 0) hq (plus.can (v := 1) (by positivity)) hk rfl (by simp [interp])
  obtain ⟨T⟩ := Track.relative (a := u) (b := z) (dx := -w i)
    (T.mark i) (Can.zero _ _) hk (by simp) (neg_sub ..).symm
  obtain ⟨L⟩ := Track.relative (a := u) (b := z) (dx := r i*w i)
    (L.mark i) (Can.zero _ _) hk (by simp) (neg_sub ..).symm
  let P := Track.viewer K p J z u k
  exact L.finish B C Q T P (L.earlier B o₁) bc (C.earlier Q b_q)
    (Q.earlier T o₃) (T.earlier P o₄) o₅ check

end
end Tame.Level

end
