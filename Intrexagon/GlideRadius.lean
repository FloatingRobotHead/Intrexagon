module

public import Intrexagon.AngularAvoid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {x y a b d : ℝ} {ρ : ℝ → ℝ} {A : Set Z}

structure Radius (A : Set Z) (a : ℝ) (ρ : ℝ → ℝ) : Prop where
  cont : Continuous ρ
  nn : ∀ z, 0 ≤ ρ z
  bound : ∀ z, ρ z ≤ 1
  pos : ∀ z, 0 < ρ z ↔ a < z
  strict : ∀ x y, a < x → x < y → ρ x < ρ y
  safe : ∀ z, a < z → ∀ r ≥ 0, (-z,r) ∈ A → ρ z < r

theorem radius_exists (k : IsCompact A) (m : (-a,0) ∈ A)
    (avoid : ∀ z > a, (-z,0) ∉ A) : ∃ ρ, Radius A a ρ := by
  have n : A.Nonempty := ⟨_,m⟩
  let g (z : ℝ) := infDist (-z,(0:ℝ)) (upward A)
  let w (z : ℝ) := Real.exp (-Real.exp (-z))
  let ρ (z) := w z * min 1 (g z)
  have nn (z : ℝ) : 0 ≤ g z := infDist_nonneg
  have pos (z : ℝ) : 0 < g z ↔ a < z := by
    refine ((upwards_closed k).notMem_iff_infDist_pos (upwards_ne n)).symm.trans ?_
    constructor
    · exact fun p => lt_of_not_ge fun e => p ⟨_,m,neg_le_neg e,rfl⟩
    rintro h ⟨⟨x,y⟩,l,le,e⟩
    change y = 0 at e
    subst y
    change x ≤ -z at le
    exact avoid (-x) (by linarith) (by rwa [neg_neg])
  have wm : StrictMono w := fun x y e =>
    Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg e)))
  have w0 (z) : 0 < w z := Real.exp_pos _
  have w1 (z) : w z < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _))
  refine ⟨ρ,⟨?_,fun z => mul_nonneg (w0 z).le (le_min zero_le_one (nn z)),?_,?_,?_,?_⟩⟩
  · have ct : Continuous g := (continuous_infDist_pt _).comp (continuous_neg.prodMk continuous_const)
    have cw : Continuous w := by unfold w; fun_prop
    exact cw.mul (continuous_const.min ct)
  · exact fun z => (mul_le_of_le_one_left (le_min zero_le_one (nn z)) (w1 z).le).trans (min_le_left _ _)
  · intro z
    dsimp only [ρ]
    rw [mul_pos_iff_of_pos_left (w0 z),lt_min_iff,and_iff_right zero_lt_one,pos]
  · intro x y e l
    have d : g x ≤ g y := higher_dist (p:=(-y,0)) (q:=(-x,0)) n rfl (neg_le_neg l.le)
    exact (mul_lt_mul_of_pos_right (wm l) (lt_min zero_lt_one ((pos _).mpr e))).trans_le
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl d) (w0 _).le)
  intro z l r p e
  have b : g z ≤ r := by
    have b : (-z,r) ∈ upward A := ⟨_,e,le_rfl,rfl⟩
    simpa only [dist_prod_same_left,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg p] using
      (infDist_le_dist_of_mem (x:=(-z,(0:ℝ))) b)
  exact (mul_lt_of_lt_one_left (lt_min zero_lt_one ((pos _).mpr l)) (w1 _)).trans_le
    ((min_le_right _ _).trans b)

end
end Tame.Angle

end
