module

public import HitField
public import ReflectBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem physicalField (F : Bool → FrameBase D.τ → ℝ → Space)
    (seam : ∀ i d u, F i (topEdge d,u) = F i (bottom d,u))
    (cont : ∀ i, Continuous (F i).uncurry)
    {ε : ℝ} (he : 0 < ε)
    (bound : ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖F i x s‖ ≤ ε) :
    ∃ G : Field, (∀ i, Continuous (G i)) ∧ (∀ i z, ‖G i z‖ ≤ ε) ∧
      ∀ i x, ∀ s ∈ Icc 0 (lastStation K), G i (vertices K D.w x,s) = F i x s := by
  choose g cg eq using fun i => D.on_vertices (F i) (seam i) (cont i)
  have pos (i z) : 0 < max ε ‖g i z‖ := he.trans_le (le_max_left _ _)
  refine ⟨fun i z => (ε / max ε ‖g i z‖) • g i z,?_,?_,?_⟩
  · exact fun i => (continuous_const.div (continuous_const.max (cg i).norm)
      (fun z => (pos i z).ne')).smul (cg i)
  · intro i z
    rw [norm_smul_of_nonneg (div_pos he (pos i z)).le,div_mul_eq_mul_div,div_le_iff₀ (pos i z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) he.le
  intro i x s hs
  dsimp only
  rw [eq i x s hs,max_eq_left (bound i x s hs),div_self he.ne',one_smul]

theorem shiftField
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (n : Space) {r : Corrections} (cr : ∀ i, Continuous (r i))
    {ε : ℝ} (he : 0 < ε)
    (bound : ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖D.shiftFrame n r i x s‖ ≤ ε) :
    ∃ G : Field, (∀ i, Continuous (G i)) ∧ (∀ i z, ‖G i z‖ ≤ ε) ∧
      ∀ i x, ∀ s ∈ Icc 0 (lastStation K), G i (vertices K D.w x,s) = D.shiftFrame n r i x s :=
  D.physicalField _ (D.shiftFrame_seam n r seam) (D.shiftFrame_cont n cr) he bound

end
end Tame.Ray.Box.ConeTest

end
