module

public import Intrexagon.StrictOrder
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
noncomputable section

theorem six_increasing {u : Fin 6 → ℝ}
    (a : u 0 < u 1) (b : u 1 < u 2) (c : u 2 < u 3) (d : u 3 < u 4) (e : u 4 < u 5) :
    StrictMono u := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> assumption

theorem six_decreasing {u : Fin 6 → ℝ}
    (a : u 1 < u 0) (b : u 2 < u 1) (c : u 3 < u 2) (d : u 4 < u 3) (e : u 5 < u 4) :
    StrictAnti u := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  fin_cases i <;> assumption

namespace Directions

private theorem ordered_forward {K : Knot} {a u v w z d : ℝ}
    (ord : a < u ∧ u < v ∧ v < w ∧ w < z ∧ z < d ∧ d < a + 1)
    (h : Minor.Certified ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d]) :
    Minor.HasCertificate K := by
  obtain ⟨au,uv,vw,wz,zd,da⟩ := ord
  let t := ![a,u,v,w,z,d]
  have mono : StrictMono t := six_increasing au uv vw wz zd
  have verts : K.curve ∘ t =
      ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d] := by
    funext i
    fin_cases i <;> rfl
  rw [← verts] at h
  exact Minor.of_cyclic K t mono da h

theorem ordered_hex {K : Knot} {a u v w z d : ℝ}
    (ord : (a < u ∧ u < v ∧ v < w ∧ w < z ∧ z < d ∧ d < a + 1) ∨
           (a < d ∧ d < z ∧ z < w ∧ w < v ∧ v < u ∧ u < a + 1))
    (h : Minor.Certified ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d]) :
    Minor.HasCertificate K := by
  rcases ord with fwd | rev
  · exact ordered_forward fwd h
  · apply ordered_forward rev
    have verts : ![K.curve a,K.curve d,K.curve z,K.curve w,K.curve v,K.curve u] =
        fun i => ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d] (-i) := by
      funext i
      fin_cases i <;> rfl
    rw [verts]
    exact h.reverse

end Directions
end
end Tame

end
