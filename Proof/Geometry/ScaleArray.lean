module

public import ConeEndpoints

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter Split
noncomputable section
variable {K : Knot}

structure ScaleArray (K : Knot) (L : Set (Set Space)) where
  H : ℝ
  pos : 0 < H
  small : H < 3/4
  R : ℕ → ConeTest K
  P : Set Space
  I : Set Space
  J : Set Space
  b : ∀ i, (R i).B
  control : Controlled (tripleLevels H) R (fun i => tripleLevels H i false) L
  pin : PinnedCone (tripleLevels H) R P I J b
  p : ℕ → ℝ
  μ : ℕ → ℕ → ℝ
  κ : ℕ → ℕ → ℝ
  params : ∀ m n k,
    let D := R (cell m n k)
    D.p = p m ∧ D.μ = μ m n ∧ D.κ.val = κ m n
  sizes : ∀ m n, 0 < p m ∧ p m < 1/2 ∧ 0 < μ m n ∧ 2*μ m n < p m ∧
    0 < κ m n ∧ κ m n ≤ (μ m n)^2 ∧ μ m n ≤ (p m)^2
  p_zero : Tendsto p atTop (𝓝 0)
  μ_zero : ∀ m, Tendsto (μ m) atTop (𝓝 0)
  gap_zero : ∀ m n, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ z : (R (cell m n k)).S, gap (R (cell m n k)).w z.val.1 false < ε
  separate : ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop,
    Trimmed (R (cell m n k)) P I J (b (cell m n k))
  both : ∀ i, ∀ A : PlaneEquation P, (R i).Opposite (b i) A

namespace ScaleArray
variable {L : Set (Set Space)} (A : ScaleArray K L)

theorem errors_zero (m n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i x, ∀ r ∈ Icc 0 (lastStation K),
      ‖(A.R (cell m n k)).E i x r‖ < ε := by
  filter_upwards [(pair_rate_tendsto A.H n).eventually (gt_mem_nhds he)] with k hk
  intro i x r hr
  apply (A.control.errors _ i x r hr).trans
  simpa only [tripleLevels_first] using hk

end ScaleArray
end
end Tame.Ray.Box

end
