module
public import FaceTests
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
namespace WeakSakuma.Position
open Matrix
noncomputable section

def cross3 (u v : R3) : R3 :=
  (u.2.1*v.2.2 - u.2.2*v.2.1, u.2.2*v.1 - u.1*v.2.2, u.1*v.2.1 - u.2.1*v.1)

theorem axes_cross (x y : R3) : axes (cross3 x y) = axes x ⨯₃ axes y := rfl

def dot (u v : R3) : ℝ := axes u ⬝ᵥ axes v

theorem dot_pos {u : R3} (ne : u ≠ 0) : 0 < dot u u := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp
    (show axes u ≠ 0 from fun e => ne (axes_injective (e.trans (map_zero axes).symm)))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (axes u j))
    ⟨i,Finset.mem_univ i,mul_self_pos.mpr h⟩

theorem dot_combo (n x y : R3) (a b : ℝ) :
    dot n (a • x + b • y) = a * dot n x + b * dot n y := by
  simp only [dot,map_add,map_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem weighted_dot (s : ℝ) (x y z : R3) : dot (s • cross3 x y) z = s * vol x y z := by
  rw [vol_cycle,vol_cycle y z x,vol_axes,dot,map_smul,smul_dotProduct,axes_cross,dotProduct_comm]
  rfl

theorem plane_pairing (a b c : R3) (r s t : ℝ) :
    dot (r • cross3 a b) (s • a + t • c) = r * t * vol a b c := by
  have zero : vol a b a = 0 := by rw [vol_cycle,vol_repeat]
  rw [dot_combo,weighted_dot,weighted_dot,zero,mul_zero,mul_zero,zero_add,mul_left_comm t r,mul_assoc]

theorem cross3_swap (u v : R3) : cross3 v u = -cross3 u v := by
  apply axes_injective
  rw [map_neg,axes_cross,axes_cross,cross_anticomm]

theorem cross3_cycle (a b c : R3) : cross3 (c-b) (a-b) = cross3 (b-a) (c-a) := by
  apply axes_injective
  rw [axes_cross,axes_cross,← neg_sub b a,map_neg,← sub_sub_sub_cancel_right c b a,
    map_sub,map_sub,LinearMap.sub_apply,map_neg,map_neg,cross_self,neg_zero,sub_zero,cross_anticomm]

theorem det_dot {D A B m n : R3} (md : dot m D = 0) (nd : dot n D = 0)
    (ma : dot m A = 0) :
    vol D A B * vol m n D = dot m B * -(dot n A * dot D D) := by
  let M (x y z : R3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![axes x,axes y,axes z]
  have det (x y z : R3) : (M x y z).det = vol x y z := by
    rw [vol_axes,triple_product_eq_det]
    rfl
  have product (i j : Fin 3) : (M m n D * (M D A B).transpose) i j =
      dot (![m,n,D] i) (![D,A,B] j) := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [mul_comm,← det,← det,← Matrix.det_transpose (M D A B),← Matrix.det_mul,
    Matrix.det_fin_three]
  simp [product,md,nd,ma]
  ring

theorem cross3_motion (u v n : R3) (s r t : ℝ) {w : R3}
    (d : w = r • u + t • v) (flat : dot n w = 0) :
    t * vol (s • cross3 u v) n w = s * dot n u * dot w w := by
  have eq : r * dot n u + t * dot n v = 0 := by rw [← dot_combo,← d,flat]
  have norm : dot w w = r * dot w u + t * dot w v := by rw [← dot_combo,← d]
  rw [vol_axes,map_smul,axes_cross,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (axes u ⨯₃ axes v),cross_dot_cross,norm]
  unfold dot at *
  linear_combination -s * (axes w ⬝ᵥ axes u) * eq

end
end WeakSakuma.Position
end
