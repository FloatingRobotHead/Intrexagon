module

public import Tame.RemoveCutoffs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split
open Tame.Model Set Metric
noncomputable section

namespace Inputs
variable (τ : ℝ) (K : Knot) {ρ σ : ℝ}

def marginSet (ρ σ : ℝ) : Set (Inputs τ) :=
  {x | K.curve (l τ x).1 = second K (z τ x) ∧
    Gaps (z τ x) (a τ x) (b τ x) σ ∧ σ ≤ |r τ x - s τ x| ∧
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) (z τ x) (r τ x) ∧
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) (z τ x) (s τ x)}

theorem closed_marginSet (ht : 0 < τ) (ρ σ : ℝ) :
    IsClosed (marginSet τ K ρ σ) := by
  have closedGaps : IsClosed {x | Gaps (z τ x) (a τ x) (b τ x) σ} :=
    (isClosed_le continuous_const (ca τ).subtype_val).inter
      ((isClosed_le continuous_const ((cz τ).snd.subtype_val.sub (ca τ).subtype_val)).inter
        ((isClosed_le continuous_const ((cb τ).subtype_val.sub (cz τ).snd.subtype_val)).inter
          (isClosed_le continuous_const (continuous_const.sub (cb τ).subtype_val))))
  have cp := continuous_progress (K := range K.curve) (secant_continuous K ht)
  exact (isClosed_eq (K.continuous.comp (cl τ).fst.subtype_val) (cW τ K)).inter
    (closedGaps.inter ((isClosed_le continuous_const ((cr τ).sub (cs τ)).abs).inter
      ((isClosed_le continuous_const (cp.comp ((cz τ).prodMk (cr τ)))).inter
        (isClosed_le continuous_const (cp.comp ((cz τ).prodMk (cs τ)))))))

theorem valid_marginSet (ht : 0 < τ) (hp : 0 < ρ) (hs : 0 < σ)
    {x : Inputs τ} (hx : x ∈ marginSet τ K ρ σ) : Valid τ K x := by
  obtain ⟨anchor,⟨a,b,c,d⟩,sep,hr,hb⟩ := hx
  constructor
  · change second K (z τ x) - K.curve (l τ x).1 ∈ Submodule.span ℝ {(l τ x).2.val}
    rw [anchor,sub_self]
    exact Submodule.zero_mem _
  rintro ⟨_,_,red,blue⟩
  refine ⟨ht,hs.trans_le a,sub_pos.mp (hs.trans_le b),sub_pos.mp (hs.trans_le c),
    sub_pos.mp (hs.trans_le d),?_,red,blue,
    lt_of_lt_of_le (by positivity) hr,lt_of_lt_of_le (by positivity) hb⟩
  intro he
  simp [he,not_le.mpr hs] at sep

end Inputs

def box (K : Knot) (τ : ℝ) : Set (Inputs τ) :=
  univ ×ˢ ((Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)) ×ˢ closedBall 0 1)

theorem compact_box (K : Knot) (τ : ℝ) : IsCompact (box K τ) := by
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact isCompact_univ.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))

end
end Tame.Ray.Split

end
