module

public import Intrexagon.CleanPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Support Chord Level
noncomputable section

variable {a b d i j k l p m x M : ℝ} {J : Camera} {K : Knot} {T : Set ℝ}

theorem shear_collinear {x y z : Pt} (h : det (x-y) (z-y) = 0) (a b : ℝ) :
    det (shear a b x - shear a b y) (shear a b z - shear a b y) = 0 := by
  by_cases e : x = y
  · simp [e,det]
  obtain ⟨r,m⟩ := along_of_det (sub_ne_zero.mpr e) h
  rw [shear_eq,← map_sub,← map_sub,m,map_smul,det_turn,det_scale,det_self,mul_zero,neg_zero]

theorem on_line {X : ℝ → Pt} (neq : (X k).1 ≠ (X j).1)
    (h : ∀ u ∈ T, det (X k-X j) (X u-X j) = 0) :
    ∃ m d : ℝ, ∀ y ∈ T, (X y).2 = m*(X y).1+d := by
  let m := ((X k).2-(X j).2)/((X k).1-(X j).1)
  refine ⟨m,(X j).2-m*(X j).1,?_⟩
  intro y v
  have q := sub_eq_zero.mp (h y v)
  simp only [Prod.fst_sub,Prod.snd_sub] at q
  unfold m
  rw [← add_sub_assoc,add_sub_right_comm,← mul_sub,← sub_eq_iff_eq_add,
    div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr neq),mul_comm]
  exact q

end
end Tame.Graph

end
