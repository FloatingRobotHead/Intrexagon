module

public import Intrexagon.MarkedLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable [ProperSpace V] {H P : (ℝ × V) ≃ₜ (ℝ × V)} {A D : Set (ℝ × V)} {r : ℝ}

theorem Rising.sequence (h : Rising H) :
    ∃ G : ℕ → (ℝ × V) ≃ₜ (ℝ × V), (∀ n, Rising (G n) ∧ Both (G n)) ∧
      Tendsto G atTop (𝓝 H) := by
  have one (n : ℕ) : 0 < 1 / ((n : ℝ)+1) := by positivity
  choose G u p e using fun n : ℕ => h.on_compact (isCompact_closedBall 0 n) (one n)
  have both (K : Set (ℝ × V)) (c : IsCompact K) (ε : ℝ) (pe : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ K, dist (H x) (G n x) < ε ∧
        dist (H.symm x) ((G n).symm x) < ε := by
    obtain ⟨r,b⟩ := c.isBounded.subset_closedBall 0
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds pe)] with n n₁ n₂ x hx
    obtain ⟨a,d⟩ := e n x (closedBall_subset_closedBall n₁ (b hx))
    exact ⟨a.trans n₂,d.trans n₂⟩
  have a : Tendsto (fun n => (pair (G n)).1) atTop (𝓝 (pair H).1) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K c =>
      Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
        (both K c ε pe).mono fun _ a x e => (a x e).1
  have b : Tendsto (fun n => (pair (G n)).2) atTop (𝓝 (pair H).2) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K c =>
      Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
        (both K c ε pe).mono fun _ a x e => (a x e).2
  exact ⟨G,fun n => ⟨u n,p n⟩,pair_conv.mpr (a.prodMk_nhds b)⟩

theorem Rising.clamp (h : Rising H) (ne : A.Nonempty) (p : 0 < r)
    :
    ∃ E : (ℝ × V) ≃ₜ (ℝ × V), Made E ∧ (∀ x, dist (E x) x ≤ dist x (H x)) ∧
      EqOn E id (thickening r A)ᶜ ∧ ∀ y ∈ thickening (r/2) A, dist y (H y) < r/4 → E y = H y := by
  let w (x : ℝ × V) := Flow.halfMargin r (infDist x A)
  have wc : Continuous w := continuous_const.max
    ((continuous_const.sub (continuous_infDist_pt A)).div_const _)
  have bd (x) : w x ∈ Icc 0 r := ⟨le_max_left ..,Flow.halfMargin_le p.le infDist_nonneg⟩
  have lip (x y : ℝ × V) (e : x.2 = y.2) (l : x.1 < y.1) :
      |w x - w y| < y.1 - x.1 := by
    have d := (lipschitz_infDist_pt A).dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at d
    exact Flow.halfMargin_lip r e l d
  obtain ⟨E,g,eq⟩ := Flow.clipped_product wc bd lip H.continuous.fst h.lt
  refine ⟨E,g,fun x => ?_,fun x hx => ?_,fun y hy m => ?_⟩
  · rw [dist_comm x]
    simp only [eq,Prod.dist_eq,Real.dist_eq,add_sub_cancel_left,h.base]
    exact max_le_max (Flow.clip_bounds (bd x).1 _).2 le_rfl
  · have v : r ≤ infDist x A := le_of_not_gt fun h => hx ((mem_thickening_iff_infDist_lt ne).mpr h)
    have e : w x = 0 := le_antisymm (not_lt.mp (mt Flow.halfMargin_pos.mp v.not_gt)) (bd x).1
    rw [eq,e,Flow.clip_at_zero,add_zero]
    rfl
  have d : dist y (H y) < w y := m.trans_le (by
    apply le_max_of_le_right
    linarith only [(mem_thickening_iff_infDist_lt ne).mp hy])
  rw [dist_comm,Prod.dist_eq,Real.dist_eq] at d
  rw [eq,Flow.clip_of_small (max_lt_iff.mp d).1.le,add_sub_cancel]
  exact Prod.ext rfl (h.base y).symm

end
end Tame.PL

end
