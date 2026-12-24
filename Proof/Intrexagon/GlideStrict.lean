module

public import Intrexagon.GlideMap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {f : ℝ → Strip} {I D H : Set ℝ} {u v : Z} {i j x y t a b c d : ℝ}
  {M : Strip ≃ₜ Strip} {ρ : ℝ → ℝ} {A : Set Z}
variable (g : Glide f I D H t v A ρ c M)
include g

theorem Glide.nn (i) : 0 ≤ step f t c ρ i := mul_nonneg g.pos.le (le_max_left _ _)

theorem Glide.amount (m : j ∈ I) : ∃ r ∈ Icc 0 (step f t c ρ j),
    (M (f j)).2 = (f j).2 + r • v := by
  rw [← g.route.cover] at m
  rcases m with d|d
  · exact ⟨_,⟨g.nn _,le_rfl⟩,g.shift _ d⟩
  exact ⟨0,⟨le_rfl,g.nn _⟩,by rw [g.fix _ d,zero_smul,add_zero]⟩

theorem Glide.inside (d : 0 < step f t c ρ i) :
    dist (f i).2 (f t).2 < ρ (f i).1 := by
  have u := (mul_pos_iff_of_pos_left g.pos).mp d
  exact sub_pos.mp ((lt_max_iff.mp u).resolve_left (lt_irrefl _))

theorem Glide.pos_iff (i) :
    0 < step f t c ρ i ↔ dist (f i).2 (f t).2 < ρ (f i).1 :=
  ⟨g.inside,fun u => mul_pos g.pos (lt_max_of_lt_right (sub_pos.mpr u))⟩

theorem Glide.compare (l : (f j).1 < (f i).1)
    (eq : (f i).2 + step f t c ρ i • v = (f j).2 + d • v)
    (b : d ≤ step f t c ρ j) (p : 0 < d) :
    d < step f t c ρ i := by
  have y := g.inside (p.trans_le b)
  have lt := g.radius.strict _ _ ((g.radius.pos _).mp (dist_nonneg.trans_lt y)) l
  have ll : c * (ρ (f i).1 - dist (f i).2 (f t).2) ≤ step f t c ρ i :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) g.pos.le
  rw [step,max_eq_right (sub_nonneg.mpr y.le)] at b
  by_contra! bad
  have k : (f i).2 - (f j).2 = (d-step f t c ρ i) • v := by
    rw [sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (d • v)]
    exact eq
  have w := dist_triangle (f i).2 (f j).2 (f t).2
  rw [dist_eq_norm (f i).2 (f j).2,k,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr bad)] at w
  linarith only [b,ll,mul_le_mul_of_nonneg_left w g.pos.le,mul_lt_mul_of_pos_left lt g.pos,
    mul_le_mul_of_nonneg_right g.norm.le (sub_nonneg.mpr bad)]

theorem Glide.clearance (mi : i ∈ D) (ne : i ≠ t) (mj : j ∈ I)
    (l : (f j).1 < (f i).1) (eq : (M (f i)).2 = (M (f j)).2) :
    ρ (f i).1 < dist (f i).2 (f t).2 ∧ (f i).2 = (f j).2 := by
  obtain ⟨d,⟨p,q⟩,k⟩ := g.amount mj
  rw [g.shift i mi,k] at eq
  have z : d ≤ step f t c ρ i :=
    p.eq_or_lt.elim (fun y => y ▸ g.nn i) (fun y => (g.compare l eq q y).le)
  have y : (f j).2 = (f i).2 + (step f t c ρ i-d) • v := by
    rw [sub_smul,← add_sub_assoc,eq,add_sub_cancel_right]
  have o : ρ (f i).1 < dist (f i).2 (f t).2 := by
    by_contra! w
    have a : (f t).1 < (f i).1 := by
      rcases (dist_nonneg (x := (f i).2) (y := (f t).2)).eq_or_lt with h|h
      · exact g.route.visits _ mi ne (dist_eq_zero.mp h.symm)
      exact (g.radius.pos _).mp (h.trans_le w)
    have m : step f t c ρ i ≤ ρ (f i).1 :=
      (mul_le_of_le_one_left (le_max_left _ _) g.small).trans
        (max_le (g.radius.nn _) (sub_le_self _ dist_nonneg))
    have x := (g.clear _ mi a w).2 _ mj _
      ⟨sub_nonneg.mpr z,(sub_le_self _ p).trans m⟩ l (sub_nonneg.mpr z) y
    have v := sub_eq_zero.mp x.1
    have u : 0 < step f t c ρ i :=
      (g.pos_iff _).mpr (by rw [x.2,dist_self]; exact (g.radius.pos _).mpr a)
    exact (g.compare l eq q (u.trans_eq v)).ne v.symm
  have e := le_antisymm (le_of_not_gt fun h => o.not_gt (g.inside h)) (g.nn i)
  have b := p.antisymm (z.trans_eq e)
  rw [e,← b,sub_zero,zero_smul,add_zero] at y
  exact ⟨o,y.symm⟩

end
end Tame.Angle

end
