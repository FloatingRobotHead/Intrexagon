module

public import Tame.KnotRay

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray
open Set
noncomputable section

def CrossSpacing (K : Knot) (ρ τ σ η : ℝ) : Prop :=
  ∀ (z : Base τ) (a b : Time) (r s : ℝ), Gaps z a b σ →
    0 ≤ r → 0 ≤ s →
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z r →
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z s →
    dist (travel K (z,a)) (secant K z r) ≤ 2*η →
    dist (travel K (z,b)) (secant K z s) ≤ 2*η →
    σ ≤ |r-s|

theorem Margins.cross_spacing {K : Knot} {ρ τ σ η : ℝ} (m : Margins K ρ τ σ)
    (le : 2*η ≤ σ) : CrossSpacing K ρ τ σ η := by
  intro z a b r s gaps hr hs pr ps ar bs
  have red := (m.trim z a r hr pr (ar.trans le)).1
    (sub_nonneg.mp (m.sigma_pos.le.trans gaps.2.1))
  have blue := (m.trim z b s hs ps (bs.trans le)).2
    (sub_nonneg.mp (m.sigma_pos.le.trans gaps.2.2.1))
  exact (m.separate z a b r s red blue (ar.trans le) (bs.trans le)).2

end
end Tame.Ray

end
