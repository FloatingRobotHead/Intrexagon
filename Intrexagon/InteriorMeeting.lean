module

public import Intrexagon.TwoAngles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

variable {B X C D : Pt} {b x c d u w : ℝ}

def Meet (B X C D : Pt) (w u : ℝ) :=
  (1-w) • (B-C) + w • (X-C) = u • (D-C)

theorem Meet.cross (m : Meet B X C D w u) (mw : w ∈ Ioo 0 1) (mu : u ∈ Ioo 0 1)
    (nz : det (X-C) (D-C) ≠ 0) (z : u*d+(1-u)*c < (1-w)*b+w*x) :
    Cross B X C D b x c d := by
  have project (P : Pt) :
      (1-w)*det (B-C) P + w*det (X-C) P = u*det (D-C) P := by
    simpa only [det_form,map_add,map_smul,smul_eq_mul] using
      congrArg (Graph.form P.2 (-P.1)) m
  have i : (1-w) * f B C D = w * s X C D := by
    rw [f,s,mul_neg,eq_neg_iff_add_eq_zero,project,det_self,mul_zero]
  have j : (1-w) * t B X C = u * s X C D := by
    have e := project (X-C)
    rw [det_self,mul_zero,add_zero,det_turn (D-C)] at e
    exact e
  have k : (1-w) * q B X C D = (1-u) * s X C D := by
    rw [q,mul_sub,mul_add,i,← add_mul,add_sub_cancel,one_mul,j,sub_mul 1 u,one_mul]
  have above : (1-w) * r B X C D b x c d =
      ((1-w)*b+w*x-(u*d+(1-u)*c)) * s X C D := by
    rw [r,mul_sub,mul_sub,mul_add,mul_left_comm (1-w) x,i,
      mul_left_comm (1-w) d,j,mul_left_comm (1-w) c,k,
      sub_mul (_+_) (_+_),add_mul,add_mul,sub_add_eq_sub_sub]
    simp only [mul_assoc,mul_comm,mul_left_comm,add_comm]
  have p := sub_pos.mpr mw.2
  have g : 0 < f B C D * s X C D := by
    apply pos_of_mul_pos_right _ p.le
    rw [← mul_assoc,i,mul_assoc]
    exact mul_pos mw.1 (mul_self_pos.mpr (neg_ne_zero.mpr nz))
  have also {v α : ℝ} (e : (1-w)*v=α*s X C D) (l : 0 < α) : 0 < f B C D*v := by
    apply pos_of_mul_pos_right _ p.le
    rw [mul_left_comm,e,mul_left_comm]
    exact mul_pos l g
  exact ⟨also above (sub_pos.mpr z),g,also j mu.1,also k (sub_pos.mpr mu.2)⟩

end
end Tame.Section

end
