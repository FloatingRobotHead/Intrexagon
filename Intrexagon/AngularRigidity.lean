module

public import Intrexagon.AngularAcross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b d i j k x y z u v w r : ℝ} {I F : Set ℝ} {A : Pt} {C : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X Y : Pt}

theorem gap_zero (F : Axis) (X : Pt) :
    F.gap X = 0 ↔ F.g (shear F.a F.b X).1 = (shear F.a F.b X).2 := by
  rw [gap,div_eq_zero_iff,or_iff_left F.sign,sub_eq_zero,eq_comm]

theorem add_gap (F : Axis) (X : Pt) (r : ℝ) :
    F.gap (X+r • F.axis) = F.gap X + r := by
  rw [gap,gap,translate,axis,up _ F.nz]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,add_zero]
  rw [add_sub_right_comm,add_div,mul_div_cancel_right₀ _ F.sign]

theorem Shows.compatible (h : F.Shows C A) (g : G.Shows C A) (w : F.Agrees G C A)
    (m : A ∈ C) :
    ∀ᶠ X in 𝓝 A, F.gap X ≤ 0 → G.gap X ≤ 0 ∧ (G.gap X = 0 → F.gap X = 0) := by
  have p : ∀ᶠ X in 𝓝 A, 0 ≤ F.gap X * G.gap X := by
    by_contra t
    refine w.not_flip h m (h.agree (G:=G.flip) g ((not_eventually.mp t).mono ?_))
    intro X u
    simpa only [gap,flip,div_neg,mul_neg,neg_pos] using (neg_pos.mpr (lt_of_not_ge u))
  have k (F G : Axis) (a : F.Shows C A) (b : G.Shows C A) :
      ∀ᶠ X in 𝓝 A, F.gap X = 0 → G.gap X = 0 := by
    filter_upwards [a.round.eventually (GraphAt.graph b)] with X y e
    rw [F.round_fix ((gap_zero _ _).mp e)] at y
    exact (gap_zero _ _).mpr y
  filter_upwards [p,k F G h g,k G F g h] with X v a b l
  refine ⟨?_,b⟩
  rcases l.eq_or_lt with e|e
  · exact (a e).le
  exact le_of_not_gt fun z => v.not_gt (mul_neg_of_neg_of_pos e z)

open AffineMap

theorem strict_scale {g : ℝ → ℝ} {α β : ℝ} (f : StrictConvexOn ℝ I g)
    (a : A.1 ∈ I) (d : Y.1 ∈ I) (p : g A.1 = A.2)
    (x : X.2 ≤ g X.1) (y : g Y.1 ≤ Y.2)
    (n : α < β) (b : β < 0)
    (eq : α*(X.1-A.1) = β*(Y.1-A.1))
    (le : α*(X.2-A.2) ≤ β*(Y.2-A.2)) : X = A := by
  have an := n.trans b
  have i := div_pos_of_neg_of_neg b an
  have j := sub_pos.mpr ((div_lt_one_of_neg an).mpr n)
  rw [← sub_eq_zero,← scaled_line an.ne,mul_eq_zero,or_iff_right an.ne,sub_eq_zero] at eq
  rw [← sub_nonpos,← scaled_line an.ne] at le
  have z := sub_nonneg.mp (nonneg_of_mul_nonpos_right le an)
  have q : A.1 = Y.1 := by
    by_contra k
    have l : g (lineMap A.1 Y.1 (β/α)) < lineMap (g A.1) (g Y.1) (β/α) := by
      rw [lineMap_apply_module,lineMap_apply_module]
      exact f.2 a d k j i (sub_add_cancel _ _)
    rw [← eq,p] at l
    exact l.not_ge ((lineMap_mono_right y i.le).trans (z.trans x))
  rw [← q,lineMap_same_apply] at eq
  rw [eq,p] at x
  rw [← q,p] at y
  exact Prod.ext eq (le_antisymm x (by simpa using (lineMap_mono_right y i.le).trans z))

end Axis
end
end Tame.Angle

end
