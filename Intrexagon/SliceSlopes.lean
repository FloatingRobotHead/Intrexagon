module

public import Intrexagon.SliceGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S A B : Set Pt} {z q d u v : Pt} {σ m s x y r : ℝ}

structure Visits (A B : Set Pt) : Prop where
  first : Branch A
  last : Branch B
  upright : ∀ t ∈ A ∪ B, t.1 = 0 → 0 ≤ t.2
  right : ∃ t ∈ A ∪ B, 0 < t.1
  left : ∃ t ∈ A ∪ B, t.1 < 0
  down : ∀ m : ℚ, ∃ t ∈ A ∪ B, t.2 < (m:ℝ) * t.1
  up : ∀ (r : ℝ), 0 < r → ∀ m : ℚ, ∃ z : Pt,
    Blocks A z ∧ Blocks B z ∧ |z.1| < r ∧ (m:ℝ) * z.1 < z.2

@[simp] theorem posX (t : Pt) : X 1 t = t.1 := one_mul _
@[simp] theorem negX (t : Pt) : X (-1) t = -t.1 := neg_one_mul _

variable (g : Visits A B)
include g

theorem Visits.chord (a : Blocks A z) (b : Blocks B z) (n : σ ≠ 0)
    (md : d ∈ A ∪ B) (xz : 0 < X σ z) (xd : X σ z < X σ d) :
    z.2 / X σ z ≤ d.2 / X σ d :=
  md.elim (fun m => g.first.chord a n m xz xd) (fun m => g.last.chord b n m xz xd)

theorem Visits.ordered (l : q ∈ A ∪ B) (r : d ∈ A ∪ B) (n : q.1 < 0) (p : 0 < d.1) :
    q.2 / q.1 ≤ d.2 / d.1 := by
  by_contra! bad
  obtain ⟨m,a,b⟩ := exists_rat_btwn bad
  obtain ⟨z,u,v,x,h⟩ := g.up _ (lt_min (neg_pos.mpr n) p) m
  have y := abs_lt.mp x
  rcases lt_trichotomy z.1 0 with k|k|k
  · have c := g.chord u v (neg_ne_zero.mpr one_ne_zero) l (by simpa using k)
      (by simp only [negX]; linarith only [y.1,min_le_left (-q.1) d.1])
    rw [negX,negX,div_neg,div_neg,neg_le_neg_iff] at c
    exact ((div_lt_iff_of_neg k).mpr h).not_ge (b.le.trans c)
  · rw [k,mul_zero] at h
    exact h.not_gt (u.over _ g.first.zero k.symm)
  have c := g.chord u v one_ne_zero r (by simpa using k)
    (by simp only [posX]; exact y.2.trans_le (min_le_right _ _))
  rw [posX,posX] at c
  exact ((lt_div_iff₀ k).mpr h).not_ge (c.trans a.le)

theorem Visits.slope :
    ∃ m, Floor (A ∪ B) 1 m ∧ Fan (A ∪ B) 1 m ∧ Fan (A ∪ B) (-1) (-m) := by
  let S := {x | ∃ t ∈ A ∪ B, 0 < t.1 ∧ t.2 / t.1 = x}
  obtain ⟨d,md,p⟩ := g.right
  have sn : S.Nonempty := ⟨_,d,md,p,rfl⟩
  have lower (q : Pt) (mq : q ∈ A ∪ B) (n : q.1 < 0) : q.2 / q.1 ∈ lowerBounds S := by
    rintro _ ⟨t,mt,k,rfl⟩
    exact g.ordered mq mt n k
  obtain ⟨q,mq,n⟩ := g.left
  have bd : BddBelow S := ⟨_,lower q mq n⟩
  let m := sInf S
  have f : Floor (A ∪ B) 1 m := by
    intro t mt
    rw [posX]
    rcases lt_trichotomy t.1 0 with k|k|k
    · exact (div_le_iff_of_neg k).mp (le_csInf sn (lower _ mt k))
    · rw [k,mul_zero]; exact g.upright _ mt k
    exact (le_div_iff₀ k).mp (csInf_le bd ⟨t,mt,k,rfl⟩)
  refine ⟨m,f,?_,?_⟩
  · intro s h
    obtain ⟨_,⟨t,mt,k,rfl⟩,l⟩ := exists_lt_of_csInf_lt sn h
    exact ⟨t,mt,by simpa using k,by rw [posX]; exact (div_lt_iff₀ k).mp l⟩
  intro s h
  obtain ⟨a,ha,ka⟩ := exists_rat_btwn (show -s < m by linarith)
  obtain ⟨z,mz,y⟩ := g.down a
  have l := f z mz
  rw [posX] at l
  have x : z.1 < 0 := lt_of_not_ge (fun k => y.not_ge
    ((mul_le_mul_of_nonneg_right ka.le k).trans l))
  refine ⟨z,mz,by simpa using x,?_⟩
  rw [negX]
  linarith only [y,mul_lt_mul_of_neg_right ha x]

theorem Visits.exclusion (d : Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B))) :
    ∀ᶠ z in 𝓝 (0:Pt), Blocks A z → Blocks B z →
      z ∉ interior (convexHull ℝ (A ∪ B)) := by
  obtain ⟨m,f,a,b⟩ := g.slope
  have k : Floor (A ∪ B) (-1) (-m) := by
    intro t mt
    simpa only [negX,neg_mul_neg,posX] using f t mt
  filter_upwards [gap one_ne_zero f g.first g.last a d,
    gap (neg_ne_zero.mpr one_ne_zero) k g.first g.last b d] with z u v j l
  rcases lt_trichotomy z.1 0 with m|m|m
  · exact v j l (by simpa using m)
  · intro w
    have no := f.strict w
    rw [posX,m,mul_zero] at no
    exact no.not_gt (j.over _ g.first.zero m.symm)
  exact u j l (by simpa using m)

end
end Tame.Slice

end
