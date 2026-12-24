module

public import Tame.TriangleTest
public import Tame.Model

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Model
noncomputable section

def stationRow (x p h : ℝ) : Coeff := nomD (x-1) (x*p+h) (x*(1-p)-h)

theorem station_normal (x p h : ℝ) : Normal (stationRow x p h) := by
  unfold Normal stationRow nomD
  dsimp
  ring

theorem station_eval (A F G : Space) (x p h : ℝ) :
    point A A F G (stationRow x p h) =
      A + x • ((1-p) • F + p • G - A) + h • (G-F) := by
  simp only [point,stationRow,nomD,neg_zero,zero_smul,zero_add]
  module

private theorem xi_bounds {μ s : ℝ} (hμ : 0 < μ) (hs : 1 < s) :
    0 < ξ μ s ∧ ξ μ s < μ*s := by
  have pos := zero_lt_one.trans hs
  obtain ⟨lo,hi⟩ := bounds_X hμ hs
  have px : 0 < X μ s := by linarith only [lo,hμ]
  have l := (lt_div_iff₀ pos).mp px
  rw [zero_mul] at l
  exact ⟨l,(div_lt_iff₀ pos).mp hi⟩

theorem station_minors {b d p μ M α : ℝ} (hb : 1 < b) (bd : b < d)
    (hd : d ≤ M) (ha : 0 < α) (left : α ≤ p) (right : α ≤ 1-p)
    (hm : 0 < μ) (ma : 2*μ < α) (ma' : μ ≤ α^2)
    (small : 2*α*M^2 < d-b) :
    let v := stationRow b p (ξ μ b)
    let w := stationRow d p (-ξ μ d)
    markerCore v w ∧ v.2.1*w.2.2.1-v.2.2.1*w.2.1 < (4*M*α)*w.2.1 := by
  have b0 := zero_lt_one.trans hb
  have d0 := b0.trans bd
  have big := d0.trans_le hd
  obtain ⟨xb,bx⟩ := xi_bounds hm hb
  obtain ⟨xd,dx⟩ := xi_bounds hm (hb.trans bd)
  let Z := d*p - ξ μ d
  let W := d*(1-p) + ξ μ d
  let R := b*p + ξ μ b
  let S := b*(1-p) - ξ μ b
  have low : α/2*d < Z := by
    unfold Z
    have t : α/2 < p-μ := by linarith only [left,ma]
    linarith only [dx,mul_lt_mul_of_pos_right t d0]
  have zp := (mul_pos (half_pos ha) d0).trans low
  have wp : 0 < W := add_pos (mul_pos d0 (ha.trans_le right)) xd
  have rp : 0 < R := add_pos (mul_pos b0 (ha.trans_le left)) xb
  have sp : 0 < S := sub_pos.mpr (bx.trans (by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (by linarith only [right,ma,hm]) b0))
  have det : R*W-S*Z = d*ξ μ b + b*ξ μ d := by
    unfold R W S Z
    ring
  have pos := add_pos (mul_pos d0 xb) (mul_pos b0 xd)
  have upper : d*ξ μ b + b*ξ μ d < 2*α^2*M*d := by
    calc
      _ < d*(μ*b)+b*(μ*d) := add_lt_add (mul_lt_mul_of_pos_left bx d0)
        (mul_lt_mul_of_pos_left dx b0)
      _ = 2*μ*b*d := by ring
      _ ≤ _ := by gcongr; exact bd.le.trans hd
  have first : S*Z < R*W := sub_pos.mp (det ▸ pos)
  have second : (b-1)*W < S*(d-1) := by
    have cut : 2*α^2*M*d < (d-b)*(1-p) := calc
      _ ≤ 2*α^2*M*M := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (2*α*M^2)*α := by ring
      _ < _ := (mul_lt_mul_of_pos_right small ha).trans_le
        (mul_le_mul_of_nonneg_left right (sub_nonneg.mpr bd.le))
    unfold W S
    linarith only [upper.trans cut,xb,xd]
  simp only [stationRow,nomD,← sub_eq_add_neg,sub_neg_eq_add,markerCore,tailPos]
  refine ⟨⟨⟨rp,sp,sub_pos.mpr hb⟩,⟨zp,wp,sub_pos.mpr (hb.trans bd)⟩,first,second⟩,?_⟩
  change R*W-S*Z < 4*M*α*Z
  rw [det]
  exact upper.trans_le ((show 2*α^2*M*d = 4*M*α*(α/2*d) by ring).le.trans
    (mul_le_mul_of_nonneg_left low.le (by positivity)))

end
end Tame.Triangle

end
