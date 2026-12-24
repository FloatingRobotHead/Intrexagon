module

public import StrongPatchDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Split
noncomputable section
def FixedCharts {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K) : Prop :=
  ∀ s : Finset ℕ, s.Nonempty → ∃ (D : ConeTest K) (f : Schedule D.τ) (lo H : ℝ),
    (∀ n, D.η = (R n).η) ∧
    (∀ n : s, T n ∈ levelsIn lo H) ∧
    (∀ n : s, Nonempty (ConeTest.Chart (D.vary f (T n)) (R n))) ∧
    (∀ l ∈ levelsIn lo H, ∀ z ∈ (D.vary f l).S, GridCases K D.hw D.hs z.1) ∧
    GridControl K D.hw D.hs T D.C ∧
    ∀ G : Time → PairLevel, Continuous G → (∀ u i, G u i ∈ Icc lo H) → D.AdjustedMoves f G

end
end Tame.Ray.Box

end
