module

public import Intrexagon.MixedTriangle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j x v w s : ℝ} {D E : Set ℝ} {C U : Set Pt}
open Graph Level
open Engulf

theorem lower_reciprocal (n : depth J K t p < 0)
    (b : Bond J K p i j) (a : Bond J K p j t) :
    reciprocal J K t p i < reciprocal J K t p j :=
  (inv_lt_inv₀ (factor_positive n b.low (b.lt.trans a.lt)) (factor_positive n b.high a.lt)).mpr
    (factor_lt n b.low b.high b.lt)

theorem Scene.lower_cover (s : Scene J K t D C p)
    (a : Bond J K p i t) (c : IsCompact E) (n : E.Nonempty)
    (w : ∀ j ∈ E, LowerWeak J K p j i) :
    ∃ U, Side U (proj J K p t) ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝 j, proj J K p x ∈ closure U) ∧
      ∀ᶠ x in 𝓝 i, proj J K p x ∉ U ∧
        (proj J K p x ∈ closure U → proj J K p x ∈ weak J K p (ordinary J K p)) := by
  have si := angle_lower s.world.faithful s.neg a
  refine s.cover_barriers c n si a.low ?_
  intro j v
  obtain ⟨d,b⟩ := w j v
  have jt : Bond J K p j t := ⟨d.low,a.high,d.same.trans a.same,d.lt.trans a.lt⟩
  exact s.barrier d b (angle_lower s.world.faithful s.neg jt) si
    (factor_positive s.neg jt.low jt.lt).ne' (lower_reciprocal s.neg d a)

end
end Tame.Angle

end
