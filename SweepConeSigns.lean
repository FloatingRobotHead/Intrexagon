module

public import SweepConeDef
public import SweepConePair
public import AxisRequest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Displacement Split Set
noncomputable section

theorem sweep_ratio {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {b : Bool} {x y u v : ℝ} (ax : NearAxis f b x y) (hu : 0 < u) (hv : 0 < v)
    (ratio : if b then u ≤ v else v ≤ u) : NearAxis f b (u*x) (v*y) := by
  obtain ⟨hx,hy,h⟩ := ax
  refine ⟨mul_pos hu hx,mul_pos hv hy,?_⟩
  cases b
  · exact fun i hi => sweep_horizontal_ratio sec hx hv ratio i (h i hi)
  · exact fun i hi => sweep_vertical_ratio sec hy hu ratio i (h i hi)

variable {K : Knot} (D : ConeTest K) {P : Set Space}

variable {p : D.B} {E : PlaneEquation P} (h : D.Universal p P E)
    (z : D.S) (inside : D.base z ∈ connectedComponent p)

variable (reg : D.Regular)
include h inside reg

theorem sweep_nonneg {w : Plane} {b : Bool} (hit : D.cone E.H E.d z.val w)
    (nn : D.sweepNonneg E z b) : 0 ≤ (if b then w.2 else w.1) := by
  obtain ⟨i,j,u,v,_,eq,si,sj⟩ := D.sweep_angles h z inside hit
  have sec := D.sectors_at reg z
  have col (k : Fin 6) (t : ℝ)
      (sk : ∀ a : ℝ, 0 < a * t → D.side E.H E.d z.val k (a * Model.orient k)) :
      0 ≤ t * (if b then (D.unsigned z.val k).2 else (D.unsigned z.val k).1) := by
    by_cases hk : k = sweepAxis (!b)
    · cases b <;> simp [hk,sweepAxis,sec.Dx,sec.Vy]
    have ht : 0 ≤ t := by
      by_contra! neg
      exact nn k hk (by simpa using sk (-1) (by simpa using neg))
    apply mul_nonneg ht
    split
    · exact (sec.first k).2.1
    · exact (sec.first k).1
  rw [← eq]
  have good := add_nonneg (col i u si) (col j v sj)
  cases b <;> exact good

theorem sweep_axis_cases {s t : ℝ} (st : 0 < s*t) (b : Bool)
    (hit : D.cone E.H E.d z.val (if b then (0,t) else (t,0))) :
    D.side E.H E.d z.val (sweepAxis b) (-s) ∨
    ∃ i j : Fin 6, i < j ∧ i ≠ sweepAxis b ∧ j ≠ sweepAxis b ∧
      D.side E.H E.d z.val i ((if b then -s else s) * Model.orient i) ∧
      D.side E.H E.d z.val j (-(if b then -s else s) * Model.orient j) := by
  obtain ⟨i,j,ij,si,sj⟩ := D.sweep_dets h z inside reg hit
  have sec := D.sectors_at reg z
  have px (k : Fin 6) (h : k < 5) : 0 < (D.unsigned z.val k).1 := by
    have p := sec.det k 5 h
    rw [sec.Dx,mul_zero] at p
    exact pos_of_mul_pos_left p sec.Dy.le
  have py (k : Fin 6) (h : 0 < k) : 0 < (D.unsigned z.val k).2 := by
    have p := sec.det 0 k h
    rw [sec.Vy,zero_mul] at p
    exact pos_of_mul_pos_right p sec.Vx.le
  cases b
  · have jp : 0 < j := by omega
    have first := si s (by simpa [det,← mul_assoc] using mul_pos st (py j jp))
    by_cases e : i = 0
    · exact .inl (by simpa [sweepAxis,e,Model.orient] using first)
    refine .inr ⟨i,j,ij,e,jp.ne',first,sj (-s) ?_⟩
    simpa [det,mul_comm _ t,mul_left_comm,mul_assoc] using mul_pos st (py i (by omega))
  · have ip : i < 5 := by omega
    have second := sj s (by
      simpa [det,mul_comm _ t,mul_left_comm,mul_assoc] using mul_pos st (px i ip))
    by_cases e : j = 5
    · exact .inl (by simpa [sweepAxis,e,Model.orient] using second)
    refine .inr ⟨i,j,ij,ip.ne,e,si (-s) ?_,by simpa using second⟩
    simpa [det,← mul_assoc] using mul_pos st (px j (by omega))

variable {b rev : Bool} {x y r d : ℝ}
    (ax : NearAxis (D.unsigned z.val) b x y) (hit : D.sweepHit E z rev x y r d)
include ax hit

theorem sweep_red (nn : D.sweepNonneg E z (!rev)) : 0 ≤ r := by
  have good := D.sweep_nonneg h z inside reg hit nn
  cases rev
  · exact nonneg_of_mul_nonneg_left good ax.2.1
  · exact nonneg_of_mul_nonneg_left good ax.1

theorem sweep_vert (hz : r = 0) {s : ℝ} (sign : s = 1 ∨ s = -1) (hsd : 0 < s*d)
    (nn : D.sweepNonneg E z (!rev)) : D.side E.H E.d z.val (sweepAxis rev) (-s) := by
  have ht : 0 < s * (d * (if rev then y else x)) := by
    rw [← mul_assoc]
    exact mul_pos hsd (by split; exact ax.2.1; exact ax.1)
  have hit' : D.cone E.H E.d z.val
      (if rev then (0,d * (if rev then y else x)) else (d * (if rev then y else x),0)) := by
    cases rev <;> simpa [sweepHit,hz] using hit
  rcases D.sweep_axis_cases h z inside reg ht rev hit' with ok|⟨i,j,_,ni,nj,si,sj⟩
  · exact ok
  unfold sweepNonneg at nn
  rw [Bool.not_not] at nn
  exfalso
  rcases sign with rfl|rfl <;> cases rev
  · exact nn j nj (by simpa using sj)
  · exact nn i ni (by simpa using si)
  · exact nn i ni (by simpa using si)
  · exact nn j nj (by simpa using sj)

theorem sweep_horiz (hr : 0 < r) (hd : d = 0) :
    D.side E.H E.d z.val (sweepAxis (!rev)) (-1) ∨
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev then 1 else -1) * Model.orient i) ∧
      D.side E.H E.d z.val j (-(if rev then 1 else -1) * Model.orient j) := by
  have ht : 0 < (1:ℝ) * (r * (if rev then x else y)) :=
    mul_pos one_pos (mul_pos hr (by split; exact ax.1; exact ax.2.1))
  have hit' : D.cone E.H E.d z.val
      (if !rev then (0,r * (if rev then x else y)) else (r * (if rev then x else y),0)) := by
    cases rev <;> simpa [sweepHit,hd] using hit
  rcases D.sweep_axis_cases h z inside reg ht (!rev) hit' with ok|⟨i,j,ij,_,_,si,sj⟩
  · exact .inl ok
  right
  refine ⟨i,j,ij,?_,?_⟩
  · cases rev <;> exact si
  · cases rev <;> exact sj

theorem sweep_pos (hr : 0 < r) (hd : 0 < d) (ratio : if b = rev then r ≤ d else d ≤ r) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if b ∧ j ≠ 5 then -1 else 1) * Model.orient i) ∧
      D.side E.H E.d z.val j ((if ¬b ∧ i ≠ 0 then -1 else 1) * Model.orient j) := by
  have ax' : NearAxis (D.unsigned z.val) b
      ((if rev then r else d)*x) ((if rev then d else r)*y) := by
    apply sweep_ratio (D.sectors_at reg z) ax
    · split <;> assumption
    · split <;> assumption
    · cases b <;> cases rev <;> simpa using ratio
  exact D.axis_signs h z inside reg ax' hit

theorem sweep_neg (hr : 0 < r) (hd : d < 0) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev then 1 else -1) * Model.orient i) ∧
      D.side E.H E.d z.val j (-(if rev then 1 else -1) * Model.orient j) := by
  let w : Plane := ((if rev then r else d)*x, (if rev then d else r)*y)
  let a : ℝ := if rev then 1 else -1
  have hx : 0 < a * w.1 := by
    cases rev <;> simp [a,w,mul_pos hr ax.1,mul_neg_of_neg_of_pos hd ax.1]
  have hy : a * w.2 < 0 := by
    cases rev <;> simp [a,w,mul_pos hr ax.2.1,mul_neg_of_neg_of_pos hd ax.2.1]
  have strict (k : Fin 6) : 0 < a * det w (D.unsigned z.val k) := by
    obtain ⟨s,t,st⟩ := (D.sectors_at reg z).first k
    rw [det,mul_sub,← mul_assoc a w.1,← mul_assoc a w.2,sub_pos]
    rcases s.eq_or_lt with e|e
    · rw [← e,zero_add] at st
      rw [← e,mul_zero]
      exact mul_pos hx st
    exact (mul_neg_of_neg_of_pos hy e).trans_le (mul_nonneg hx.le t)
  obtain ⟨i,j,ij,si,sj⟩ := D.sweep_dets h z inside reg (w := w) hit
  refine ⟨i,j,ij,si a (strict j),sj (-a) ?_⟩
  rw [neg_mul,← mul_neg,show -det (D.unsigned z.val i) w = det w (D.unsigned z.val i) by
    unfold det; ring]
  exact strict i

end
end Tame.Ray.Box.ConeTest

end
