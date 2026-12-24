module

public import Intrexagon.SliceSupport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S H : Set Pt} {z q d v : Pt} {σ m s x y : ℝ}

@[simp] theorem X_zero : X σ (0:Pt) = 0 := mul_zero _

structure Branch (S : Set Pt) : Prop where
  zero : (0:Pt) ∈ S
  conn : IsPreconnected S

structure Blocks (S : Set Pt) (z : Pt) : Prop where
  out : z ∉ interior (convexHull ℝ S)
  over : ∀ t ∈ S, t.1 = z.1 → z.2 < t.2

theorem Branch.above (b : Branch S) (a : Blocks S z) (n : σ ≠ 0)
    (md : d ∈ S) (xz : 0 < X σ z) (xd : X σ z < X σ d) :
    ∃ q ∈ S, X σ q = X σ z ∧ z.2 < q.2 := by
  have c : Continuous (X σ) := continuous_const.mul continuous_fst
  obtain ⟨q,m,e⟩ := b.conn.intermediate_value b.zero md c.continuousOn
    (show X σ z ∈ Icc _ _ from ⟨by simpa using xz.le,xd.le⟩)
  exact ⟨q,m,e,a.over _ m (mul_left_cancel₀ n e)⟩

theorem Branch.lower (b : Branch S) (a : Blocks S z) (n : σ ≠ 0)
    (md : d ∈ S) (xz : 0 < X σ z) (xd : X σ z < X σ d) :
    ∃ s : ℝ, z.2 ≤ s * X σ z ∧ ∀ t ∈ S, z.2 + s * (X σ t - X σ z) ≤ t.2 := by
  obtain ⟨q,m,e,h⟩ := b.above a n md xz xd
  have o := subset_convexHull ℝ S b.zero
  obtain ⟨s,k⟩ := support (convex_convexHull ℝ S) o n (subset_convexHull ℝ S md)
    xz xd (subset_convexHull ℝ S m) e h a.out
  have v := k _ o
  rw [X_zero,zero_sub,mul_neg,← sub_eq_add_neg] at v
  exact ⟨s,sub_nonpos.mp v,fun _ y => k _ (subset_convexHull ℝ S y)⟩

theorem chord_le (a : 0 < X σ z) (b : X σ z < X σ d)
    (u : z.2 ≤ s * X σ z) (v : z.2 + s * (X σ d - X σ z) ≤ d.2) :
    z.2 / X σ z ≤ d.2 / X σ d := by
  have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ a).mpr u) (sub_nonneg.mpr b.le)
  rw [mul_sub,div_mul_cancel₀ _ a.ne',sub_le_iff_le_add'] at l
  exact (le_div_iff₀ (a.trans b)).mpr (l.trans v)

theorem Branch.chord (b : Branch S) (a : Blocks S z) (n : σ ≠ 0)
    (md : d ∈ S) (xz : 0 < X σ z) (xd : X σ z < X σ d) :
    z.2 / X σ z ≤ d.2 / X σ d := by
  obtain ⟨s,h,v⟩ := b.lower a n md xz xd
  exact chord_le xz xd h (v _ md)

theorem scale_into (c : Convex ℝ H) (o : (0:Pt) ∈ H)
    (m : q ∈ H) (p : 0 < x) (l : x < X σ q) :
    ∃ t ∈ H, X σ t = x ∧ t.2 = (x / X σ q) * q.2 := by
  have pos := p.trans l
  let a := x / X σ q
  have b := c m o (div_pos p pos).le (sub_nonneg.mpr ((div_lt_one pos).mpr l).le)
    (add_sub_cancel _ _)
  rw [smul_zero,add_zero] at b
  refine ⟨_,b,?_,rfl⟩
  rw [show X σ (a • q) = a * X σ q from mul_left_comm _ _ _]
  exact div_mul_cancel₀ _ pos.ne'

theorem wedge (o : (0:Pt) ∈ S) (md : d ∈ S) (mq : q ∈ S)
    (n : σ ≠ 0) (p : 0 < X σ z) (a : X σ z < X σ d) (b : X σ z < X σ q)
    (l : d.2 / X σ d < z.2 / X σ z) (h : z.2 / X σ z < q.2 / X σ q) :
    z ∈ interior (convexHull ℝ S) := by
  have c := convex_convexHull ℝ S
  have o' := subset_convexHull ℝ S o
  obtain ⟨t,mt,e,ht⟩ := scale_into c o' (subset_convexHull ℝ S mq) p b
  have v : z.2 < t.2 := by
    rw [ht,div_mul_eq_mul_div,lt_div_iff₀ (p.trans b)]
    rw [div_lt_div_iff₀ p (p.trans b)] at h
    rwa [mul_comm (X σ z)]
  by_contra out
  obtain ⟨s,k⟩ := support c o' n (subset_convexHull ℝ S md) p a mt e v out
  have y := k _ o'
  rw [X_zero,zero_sub,mul_neg,← sub_eq_add_neg] at y
  exact l.not_ge (chord_le p a (sub_nonpos.mp y) (k _ (subset_convexHull ℝ S md)))

end
end Tame.Slice

end
