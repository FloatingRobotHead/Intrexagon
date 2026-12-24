module

public import Intrexagon.PlaneCodes
public import Intrexagon.SignedDirection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p a b c x y z u t : ℝ}

theorem linear_on (hu : front J K p u) (nz : (proj J K p b).2 ≠ 0)
    (eq : Chord.t (proj J K p b) (proj J K p u) (x,0) = 0) :
    J.X (ray K p u) = x * J.L (ray K p u) +
      ((proj J K p b).1 - x) / (proj J K p b).2 * J.Y (ray K p u) := by
  have hl : alt J K p u * J.L (ray K p u) = 1 := inv_mul_cancel₀ (ne_of_gt hu)
  simp only [Chord.t,det,Prod.fst_sub,Prod.snd_sub,sub_zero] at eq
  apply mul_left_cancel₀ hu.pos.ne'
  rw [mul_add,mul_left_comm _ x,hl,mul_one,mul_left_comm (alt J K p u) (_ / _),
    div_mul_eq_mul_div,add_comm x,← sub_eq_iff_eq_add,eq_div_iff nz]
  change ((proj J K p u).1 - x) * (proj J K p b).2 =
    ((proj J K p b).1 - x) * (proj J K p u).2
  exact (mul_comm _ _).trans (sub_eq_zero.mp eq).symm

theorem plane_area (m : AtPlane J K p a x y) (n : AtPlane J K p c x z)
    (ne : y ≠ z) (nz : (proj J K p b).2 ≠ 0) :
    area (J.L ∘ K.curve) (J.Y ∘ K.curve) a b c ≠ 0 := by
  have l := separated_depth m n ne
  have g := m.level
  have h := n.level
  have off : J.Y (ray K p b) ≠ 0 := right_ne_zero_of_mul nz
  simp only [ray,signal,Function.comp_apply,map_sub] at l g h off
  rw [sub_sub_sub_cancel_right] at l
  simp only [area,Function.comp_apply,sub_eq_zero.mp g,sub_eq_zero.mp h,sub_self,
    mul_zero,sub_zero]
  exact mul_ne_zero l off

theorem outside_through {v : ℝ} (av : Avoid J K p p)
    (m : AtPlane J K p a x y) (n : AtPlane J K p c x z) (ne : y ≠ z)
    (ab : a < b) (bc : b < c) (nz : (proj J K p b).2 ≠ 0)
    (other : (proj J K p v).2 ≠ 0) (live : ∀ u ∈ Ioo a c, front J K p u) :
    ∃ u ∈ Ioo a c, Chord.t (proj J K p v) (proj J K p u) (proj J K p c) ≠ 0 := by
  by_contra! eq
  rw [on_proj n] at eq
  obtain ⟨a',b',c'⟩ := trace_between ab bc
  exact av.trace (plane_area m n ne nz) a' b' c' fun i u => linear_on (live _ u) other (eq i u)

end
end Tame.Chord

end
