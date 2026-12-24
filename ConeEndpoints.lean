module

public import ShapeBoundary
public import EndGaps
public import ForcedSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter Split
noncomputable section
variable {K : Knot} {H : ℝ} {R : ℕ → ConeTest K} {P I J : Set Space}
    {b : ∀ n, (R n).B} {budget : ℕ → ℝ} {L : Set (Set Space)}

def Trimmed (D : ConeTest K) (P I J : Set Space) (b : D.B) : Prop :=
  ∀ z : D.S, D.base z ∈ connectedComponent b →
    WithinIntervals K D.w z.val.1 I J ∧
    ¬ ((D.base z).val 0 ∈ K.activeImage P ∧ (D.base z).val 1 ∈ K.activeImage P) ∧
    ¬ ((D.base z).val 2 ∈ K.activeImage P ∧ (D.base z).val 3 ∈ K.activeImage P)

theorem Controlled.short_front (h : Controlled (tripleLevels H) R budget L) (pos : 0 < H) (small : H < 3/4) (m n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : (R (cell m n k)).S, gap (R (cell m n k)).w z.val.1 false < ε := by
  by_contra! many
  obtain ⟨f,mono,bad⟩ := extraction_of_frequently_atTop many
  choose z big using bad
  obtain ⟨φ,_,_,_,cv,zero,_⟩ := h.array_limit pos small m (fun j => Nat.pair n (f j))
    (tendsto_atTop_mono (fun j => Nat.right_le_pair n (f j)) mono.tendsto_atTop) z
  have d := (continuous_subtype_val.tendsto _).comp (cv.fst_nhds.snd_nhds.apply_nhds false)
  obtain ⟨j,u⟩ := (d.eventually (gt_mem_nhds (zero.trans_lt he))).exists
  exact (big (φ j)).not_gt ((atZero_gap h.toSeries _ _ false).symm.trans_lt u)

theorem PinnedCone.trim (pin : PinnedCone (tripleLevels H) R P I J b)
    (h : Controlled (tripleLevels H) R budget L) (hH : 0 < H) (smallH : H < 3/4) :
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop,
      Trimmed (R (cell m n k)) P I J (b (cell m n k)) := by
  obtain ⟨u,hu,front⟩ := endpoint_gap_lower pin.listed pin.left
  obtain ⟨v,hv,rear⟩ := endpoint_growth_lower pin.listed pin.right
  obtain ⟨a,ha,arc⟩ := h.toSeries.arcs pin.listed pin.left pin.right
  filter_upwards [(rate_tendsto H).eventually (gt_mem_nhds ha),
    (rate_tendsto H).eventually (gt_mem_nhds (half_pos hv))] with m hm small
  intro n
  filter_upwards [h.short_front hH smallH m n hu,
    (pair_rate_tendsto H n).eventually (gt_mem_nhds ha)] with k short hk
  let j := cell m n k
  have levels : ∀ i, tripleLevels H j i < a := by
    intro i
    cases i
    · simpa only [j,tripleLevels_first] using hk
    simpa only [j,tripleLevels_second] using hm
  intro z hz
  obtain ⟨f0,f1,f2,f3⟩ := pin.ends j _ hz
  refine ⟨arc j levels z (pin.ends j _ hz),?_,?_⟩
  · rintro ⟨x,y⟩
    exact (short z).not_ge (front (R j).ht (R j).hw (R j).hs z.val.1 ⟨f0,x⟩ ⟨f1,y⟩)
  rintro ⟨x,y⟩
  have eq := z.property.1 true
  rw [h.levels j,tripleLevels_second] at eq
  have mul := ((h.marked j).bc true z.val.1).1
  have pos : 0 < growth K (R j).hw (R j).hs z.val.1 true := by
    apply pos_of_mul_pos_left _ (show 0 ≤ (R j).C true z.val.1 by linarith)
    exact eq.symm ▸ rate_pos hH m
  have ge := rear (R j).ht (R j).hw (R j).hs z.val.1 ⟨f2,x⟩ ⟨f3,y⟩ pos
  change rate H m < v/2 at small
  exact (h.toSeries.growth_small hv j z true (by rwa [tripleLevels_second])).not_ge ge

theorem PinnedCone.signs {T : ℕ → PairLevel} (pin : PinnedCone T R P I J b)
    (s : Series T R) (j : ℕ) (A : PlaneEquation P) : (R j).Opposite (b j) A :=
  (R j).opposite_of_universal (s.marked j).reg (pin.universal j A)

end
end Tame.Ray.Box

end
