module

public import Intrexagon.Strict
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section
variable {R S : Rows} {v : Fin 6 → Space}

theorem m_transform (F : Row →ₗ[ℝ] Row) (w : Fin 6 → ℝ)
    (e : ∀ i, R i = w i • F (S i)) (i j k l : Fin 6) :
    m R i j k l = (w i * w j * w k * w l) * (LinearMap.toMatrix' F).det * m S i j k l := by
  let q : Fin 4 → Fin 6 := ![i,j,k,l]
  have a (T : Rows) (x y : Fin 4) : (frame T i j k l)ᵀ x y = T (q y) x := by
    revert y
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have eq : (frame R i j k l)ᵀ = Matrix.of (fun x y =>
      w (q y) * (LinearMap.toMatrix' F * (frame S i j k l)ᵀ) x y) := by
    ext x y
    simp only [a,e,Matrix.of_apply,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul]
    rw [← LinearMap.toMatrix'_mulVec]
    rfl
  rw [m,← det_transpose,eq,det_mul_row,det_mul,det_transpose,Fin.prod_univ_four,← mul_assoc]
  rfl

private theorem same_sign {x y g z d a b : ℝ}
    (k : 0 < a) (l : 0 < b) (e : x = a*d*g) (f : y = b*d*z) (h : 0 < x*y) : 0 < g*z := by
  rw [e,f,show a*d*g*(b*d*z) = a*b*d^2*(g*z) by ring] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem Test.pull (p : Test R) (F : Row →ₗ[ℝ] Row) (w : Fin 6 → ℝ) (v : ∀ i, 0 < w i)
    (e : ∀ i, R i = w i • F (S i)) : Test S := by
  have a (i j k l) : 0 < w i * w j * w k * w l :=
    mul_pos (mul_pos (mul_pos (v i) (v j)) (v k)) (v l)
  have c := m_transform F w e
  have u : base R = (w 1*w 3*w 4*w 5)*(LinearMap.toMatrix' F).det*base S := c 1 3 4 5
  have pos (i j k l) := same_sign (a 1 3 4 5) (a i j k l) u (c i j k l)
  have neg (i j k l) : 0 < base R * (-m R i j k l) → 0 < base S * (-m S i j k l) :=
    same_sign (a 1 3 4 5) (a i j k l) u (by rw [c,mul_neg])
  exact ⟨fun h => p.independent (by rw [u,h,mul_zero]),neg _ _ _ _ p.e,pos _ _ _ _ p.f,
    neg _ _ _ _ p.h,pos _ _ _ _ p.L,neg _ _ _ _ p.s,neg _ _ _ _ p.t,pos _ _ _ _ p.q,
    pos _ _ _ _ p.r,neg _ _ _ _ p.st,neg _ _ _ _ p.tq⟩

end
end Tame.Minor

end
