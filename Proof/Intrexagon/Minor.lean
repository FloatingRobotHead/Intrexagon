module

public import Tame.Statement
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
open Set Filter Topology Matrix Module
noncomputable section

abbrev Row := Fin 4 → ℝ
abbrev Rows := Fin 6 → Row
abbrev Square := Matrix (Fin 4) (Fin 4) ℝ

def frame (R : Rows) (i j k l : Fin 6) : Square := Matrix.of ![R i,R j,R k,R l]

def m (R : Rows) (i j k l : Fin 6) := (frame R i j k l).det
def base (R : Rows) := m R 1 3 4 5

structure Test (R : Rows) : Prop where
  independent : base R ≠ 0
  e : 0 < base R * (-m R 0 3 4 5)
  f : 0 < base R * m R 0 1 3 5
  h : 0 < base R * (-m R 0 1 4 5)
  L : 0 < base R * m R 0 1 3 4
  s : 0 < base R * (-m R 2 3 4 5)
  t : 0 < base R * (-m R 1 2 3 5)
  q : 0 < base R * m R 1 2 4 5
  r : 0 < base R * m R 1 2 3 4
  st : 0 < base R * (-m R 0 2 3 5)
  tq : 0 < base R * (-m R 0 1 2 5)

theorem cont_m (i j k l : Fin 6) : Continuous (fun R => m R i j k l) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  fin_cases a
  · exact (continuous_apply b).comp (continuous_apply i)
  · exact (continuous_apply b).comp (continuous_apply j)
  · exact (continuous_apply b).comp (continuous_apply k)
  · exact (continuous_apply b).comp (continuous_apply l)

theorem cont_base : Continuous base := cont_m 1 3 4 5

theorem Test.stable {R : Rows} (u : Test R) : ∀ᶠ S in 𝓝 R, Test S := by
  have p {g : Rows → ℝ} (c : Continuous g) (h : 0 < g R) : ∀ᶠ S in 𝓝 R, 0 < g S :=
    (c.tendsto R).eventually (lt_mem_nhds h)
  have ne := (cont_base.tendsto R).eventually (eventually_ne_nhds u.independent)
  filter_upwards [ne,p (cont_base.mul (cont_m 0 3 4 5).neg) u.e,
    p (cont_base.mul (cont_m 0 1 3 5)) u.f,p (cont_base.mul (cont_m 0 1 4 5).neg) u.h,
    p (cont_base.mul (cont_m 0 1 3 4)) u.L,p (cont_base.mul (cont_m 2 3 4 5).neg) u.s,
    p (cont_base.mul (cont_m 1 2 3 5).neg) u.t,p (cont_base.mul (cont_m 1 2 4 5)) u.q,
    p (cont_base.mul (cont_m 1 2 3 4)) u.r,p (cont_base.mul (cont_m 0 2 3 5).neg) u.st,
    p (cont_base.mul (cont_m 0 1 2 5).neg) u.tq] with S a b c d e f g h i j k
  exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩

theorem span_frame {R : Rows} (ne : base R ≠ 0) :
    Submodule.span ℝ (range ![R 1,R 3,R 4,R 5]) = ⊤ :=
  (Matrix.linearIndependent_rows_of_det_ne_zero (A := frame R 1 3 4 5) ne
    ).span_eq_top_of_card_eq_finrank (by simp)

theorem coords {R : Rows} (ne : base R ≠ 0) (X : Row) :
    ∃ a b c d : ℝ, X = a • R 1 + b • R 3 + c • R 4 + d • R 5 := by
  obtain ⟨u,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show X ∈ Submodule.span ℝ (range ![R 1,R 3,R 4,R 5]) by rw [span_frame ne]; trivial)
  rw [Fin.sum_univ_four] at eq
  exact ⟨u 0,u 1,u 2,u 3,eq.symm⟩

def triple (a b c d e f g h i : ℝ) :=
  a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

def volume (A B C D : Row) :=
  A 0 * triple (B 1) (B 2) (B 3) (C 1) (C 2) (C 3) (D 1) (D 2) (D 3)
  - A 1 * triple (B 0) (B 2) (B 3) (C 0) (C 2) (C 3) (D 0) (D 2) (D 3)
  + A 2 * triple (B 0) (B 1) (B 3) (C 0) (C 1) (C 3) (D 0) (D 1) (D 3)
  - A 3 * triple (B 0) (B 1) (B 2) (C 0) (C 1) (C 2) (D 0) (D 1) (D 2)

theorem four (R : Rows) (i j k l : Fin 6) :
    m R i j k l = volume (R i) (R j) (R k) (R l) := by
  unfold m
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change 1 * (R i 0) * triple (R j 1) (R j 2) (R j 3) (R k 1) (R k 2) (R k 3)
      (R l 1) (R l 2) (R l 3)
    + (-1)^1 * (R i 1) * triple (R j 0) (R j 2) (R j 3) (R k 0) (R k 2) (R k 3)
      (R l 0) (R l 2) (R l 3)
    + (-1)^2 * (R i 2) * triple (R j 0) (R j 1) (R j 3) (R k 0) (R k 1) (R k 3)
      (R l 0) (R l 1) (R l 3)
    + (-1)^3 * (R i 3) * triple (R j 0) (R j 1) (R j 2) (R k 0) (R k 1) (R k 2)
      (R l 0) (R l 1) (R l 2) = _
  unfold volume
  ring

end
end Tame.Minor

end
