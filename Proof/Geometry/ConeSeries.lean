module

public import ShapePatch
public import ShapeCertificate
public import ShapePair
public import PathFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Split
noncomputable section

def ArbitrarilySmall (T : ℕ → PairLevel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i, T n i < ε

structure Controlled {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K)
    (budget : ℕ → ℝ) (L : Set (Set Space)) : Prop extends Series T R where
  errors : ∀ n i x, ∀ r ∈ Icc 0 (lastStation K), ‖(R n).E i x r‖ < budget n
  boundary : ∀ n (x : FrameBase (R 0).τ) (l : LineParam), (∀ k, vertices K 0 x k ∈ through K l) →
    Rear.freeKey K (x,l) ∈ closure {d | ∃ j, ∃ y : FrameBase (R j).τ,
      growth K (R j).hw (R j).hs y true * (R j).C true y = T n true ∧
      Rear.key K (R j).hw (R j).hs y = d} →
    Rear.BoundaryStraddling K L x l
  radius_bound : (R 0).η ≤ (R 0).σ / 4
  blue_margin : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ z : (R i).S,
    ε ≤ timesOf (R i).hw (R i).hs z.val 5 - timesOf (R i).hw (R i).hs z.val 4

end
end Tame.Ray.Box

end
