module

public import ArcAxes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle

theorem lateral_span {P : Fin 5 → Space} {h : Fin 5 → ℝ} {L X H : Space →ₗ[ℝ] ℝ}
    {M n : Space} {c d a : ℝ} (plane : ∀ i, H (P i) = d) (line : ∀ i, X (P i) = a)
    (off : H M ≠ d) (hn : H n = 0) (xn : X n = 1) (ne : L (P 2-P 0) ≠ 0)
    (eq2 : h 2 - h 0 = c * L (P 2-P 0)) (eq3 : h 3 - h 0 = 1+c*L (P 3-P 0)) :
    let Q := fun i => P i + h i • n
    Submodule.span ℝ {M-Q 0,Q 2-Q 0,Q 3-Q 0} = ⊤ := by
  intro Q
  let K := L - L n • X
  let F := X - c • K
  have qh (i) : H (Q i) = d := by simp [Q,plane,hn]
  have qx (i) : X (Q i-Q 0) = h i - h 0 := by simp [Q,line,xn]
  have qk (i) : K (Q i-Q 0) = L (P i-P 0) := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,qx,smul_eq_mul]
    simp only [Q,map_sub,map_add,map_smul,smul_eq_mul]
    ring
  have qf (i) : F (Q i-Q 0) = h i - h 0 - c * L (P i-P 0) := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,qx,qk,smul_eq_mul]
  have nz : Q 2-Q 0 ≠ 0 := fun eq => ne (by rw [← qk,eq,map_zero])
  have sep : Q 3-Q 0 ∉ Submodule.span ℝ {Q 2-Q 0} :=
    Arc.off_span F (by rw [qf,eq2,sub_self]) (by simp [qf,eq3])
  refine Arc.span_with_normal (H := H) (n := M-Q 0)
    (by rw [map_sub,qh]; exact sub_ne_zero.mpr off) (by simp [qh]) (by simp [qh])
    nz sep ?_ ?_ ?_ <;> exact Submodule.subset_span (by simp)

end Tame.Triangle

end
