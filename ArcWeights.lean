module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc
open Filter Topology

theorem weights {y m β g w a b : ℝ}
    (hy : 0 < y) (ym : y < m) (hm : m < 1) (pb : 0 < β)
    (pa : 0 < a) (nb : b < 0) :
    ∃ q r l j u v : ℝ, 0 < q ∧ q < 1 ∧ 0 < r ∧ 0 < l ∧ 0 < j ∧ 0 < u ∧ v < 0 ∧
      r + l + j = 1 ∧ (1-y)*u + y*v = β ∧ r*β + l + j*v = 0 ∧
      m = r*y + l*w + j ∧ (1-q)*a + q*b = l*g := by
  let q (l : ℝ) := (a-l*g)/(a-b)
  let j (l : ℝ) := (m - y - l*(w-y))/(1-y)
  let r (l : ℝ) := 1-l-j l
  have ab : 0 < a-b := sub_pos.mpr (nb.trans pa)
  have dy : 0 < 1-y := sub_pos.mpr (ym.trans hm)
  have eq (l : ℝ) : q l * (a-b) = a-l*g := div_mul_cancel₀ _ ab.ne'
  have ej (l : ℝ) : j l * (1-y) = m - y - l*(w-y) :=
    div_mul_cancel₀ _ dy.ne'
  have q0 : 0 < q 0 := div_pos (by simpa using pa) ab
  have q1 : q 0 < 1 := (div_lt_one ab).mpr (by linarith only [nb])
  have j0 : j 0 = (m-y)/(1-y) := by simp only [j,zero_mul,sub_zero]
  have pj : 0 < j 0 := j0.symm ▸ div_pos (sub_pos.mpr ym) dy
  have pr : 0 < r 0 := by
    simp only [r,j0,sub_zero]
    exact sub_pos.mpr ((div_lt_one dy).mpr (sub_lt_sub_right hm y))
  have cq : Continuous q := (continuous_const.sub (continuous_id.mul continuous_const)).div_const _
  have cj : Continuous j := (continuous_const.sub (continuous_id.mul continuous_const)).div_const _
  have cr : Continuous r := (continuous_const.sub continuous_id).sub cj
  have ok : ∀ᶠ l in 𝓝 (0:ℝ), 0 < q l ∧ q l < 1 ∧ 0 < r l ∧ 0 < j l :=
    ((cq.tendsto 0).eventually_const_lt q0).and
      (((cq.tendsto 0).eventually_lt_const q1).and
        (((cr.tendsto 0).eventually_const_lt pr).and ((cj.tendsto 0).eventually_const_lt pj)))
  obtain ⟨l,⟨ql,qu,rl,jl⟩,hl⟩ := ((ok.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  change 0 < l at hl
  let v := -(r l*β+l)/j l
  let u := (β-y*v)/(1-y)
  have nv : v < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos (mul_pos rl pb) hl)) jl
  have pu : 0 < u := div_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg hy nv).trans pb)) dy
  refine ⟨q l,r l,l,j l,u,v,ql,qu,rl,hl,jl,pu,nv,?_,?_,?_,?_,?_⟩
  · dsimp [r]; ring
  · rw [mul_comm (1-y), show u*(1-y) = β-y*v from div_mul_cancel₀ _ dy.ne', sub_add_cancel]
  · rw [mul_comm (j l), show v*j l = -(r l*β+l) from div_mul_cancel₀ _ jl.ne', add_neg_cancel]
  · dsimp only [r]
    linear_combination -(ej l)
  · linear_combination -(eq l)

end Tame.Arc

end
