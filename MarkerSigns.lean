module

public import Tame.Statement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology

def Partner (b : Bool) (h : ℝ → ℝ) (d e f g t : ℝ) : Prop :=
  if b then
    (∃ᶠ x in 𝓝 e, h x < d) ∨ (∃ᶠ x in 𝓝 f, d < h x) ∨
    (∃ᶠ x in 𝓝 g, d < h x) ∨ (∃ᶠ x in 𝓝 t, h x < d)
  else
    (∃ᶠ x in 𝓝 e, d < h x) ∨ (∃ᶠ x in 𝓝 f, h x < d) ∨
    (∃ᶠ x in 𝓝 g, h x < d) ∨ (∃ᶠ x in 𝓝 t, d < h x)

def Available (h : ℝ → ℝ) (d i e : ℝ) : Prop :=
  e ≠ 0 → ∃ᶠ x in 𝓝 i, 0 < (h x-d)*e

namespace Available
variable {h : ℝ → ℝ} {d i e f r : ℝ}

theorem stay (i : ℝ) : Available h d i 0 := fun ne => (ne rfl).elim

theorem up (freq : ∃ᶠ x in 𝓝 i, d < h x) (pos : 0 < e) : Available h d i e :=
  fun _ => freq.mono fun _ hx => mul_pos (sub_pos.mpr hx) pos

theorem down (freq : ∃ᶠ x in 𝓝 i, h x < d) : Available h d i (-1) :=
  fun _ => freq.mono fun _ hx =>
    mul_pos_of_neg_of_neg (sub_neg.mpr hx) (neg_lt_zero.mpr zero_lt_one)

theorem perturb (a : Available h d i e) (b : Available h d i f) (hr : 0 < r) :
    Available h d i (e + f*r) := by
  intro ne
  have same {x : ℝ} (ok : Available h d i x) (hx : 0 < (e+f*r)*x) :
      ∃ᶠ y in 𝓝 i, 0 < (h y-d)*(e+f*r) := by
    apply (ok (right_ne_zero_of_mul hx.ne')).mono
    intro y hy
    apply pos_of_mul_pos_left _ (sq_nonneg x)
    convert mul_pos hy hx using 1
    ring
  by_cases pos : 0 < (e+f*r)*e
  · exact same a pos
  apply same b
  apply pos_of_mul_pos_left _ hr.le
  rw [mul_assoc]
  have sq := mul_self_pos.mpr ne
  rw [mul_add] at sq
  exact sq.trans_le (add_le_of_nonpos_left (le_of_not_gt pos))

end Available
end Tame.Triangle

end
