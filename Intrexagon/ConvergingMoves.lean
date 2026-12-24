module

public import Intrexagon.PLLimit
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Filter Topology Set Metric
noncomputable section

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [LocallyCompactSpace U] [SigmaCompactSpace U] [CompleteSpace U]

omit [NormedSpace ℝ U] [SigmaCompactSpace U] [CompleteSpace U] in
theorem close_pairs {M : U ≃ₜ U} (G : ℕ → U ≃ₜ U) {d : ℕ → ℝ}
    (t : Tendsto d atTop (𝓝 0)) (h : ∀ n x, dist (G n x) x < d n) :
    Tendsto (fun n => pair (M.trans (G n))) atTop (𝓝 (pair M)) := by
  have g : TendstoUniformly (fun n x => G n x) id atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε e
    filter_upwards [t.eventually (gt_mem_nhds e)] with n u x
    rw [dist_comm]
    exact (h _ _).trans u
  have j : TendstoUniformly (fun n x => (G n).symm x) id atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε e
    filter_upwards [t.eventually (gt_mem_nhds e)] with n u x
    simpa only [Homeomorph.apply_symm_apply,id_eq] using (h n ((G n).symm x)).trans u
  have a : Tendsto (fun n => (pair (G n)).1) atTop (𝓝 (ContinuousMap.id U)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ _ =>
      g.tendstoUniformlyOn
  have b : Tendsto (fun n => (pair (G n)).2) atTop (𝓝 (ContinuousMap.id U)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ _ =>
      j.tendstoUniformlyOn
  exact (a.compCM (tendsto_const_nhds (x := (pair M).1))).prodMk_nhds
    ((tendsto_const_nhds (x := (pair M).2)).compCM b)

omit [NormedSpace ℝ U] [SigmaCompactSpace U] [CompleteSpace U] in
theorem pair_limit {F : ℕ → U ≃ₜ U} {p : C(U,U) × C(U,U)}
    (t : Tendsto (fun n => pair (F n)) atTop (𝓝 p)) :
    ∃ M : U ≃ₜ U, pair M = p := by
  have a : p.2.comp p.1 = ContinuousMap.id U := by
    apply tendsto_nhds_unique (t.snd_nhds.compCM t.fst_nhds)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    ext x
    exact ((F n).symm_apply_apply x).symm
  have b : p.1.comp p.2 = ContinuousMap.id U := by
    apply tendsto_nhds_unique (t.fst_nhds.compCM t.snd_nhds)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    ext x
    exact ((F n).apply_symm_apply x).symm
  exact ⟨⟨⟨p.1,p.2,fun x => DFunLike.congr_fun a x,fun x => DFunLike.congr_fun b x⟩,
    p.1.continuous,p.2.continuous⟩,rfl⟩

theorem convergent_moves (V : ℕ → (U ≃ₜ U) → Prop)
    (R : ℕ → (U ≃ₜ U) → (U ≃ₜ U) → Prop)
    {A : U ≃ₜ U} (start : V 0 A)
    (step : ∀ n M, V n M → ∀ ε : ℝ, 0 < ε →
      ∃ N : U ≃ₜ U, (∀ x, dist (N x) x < ε) ∧ V (n+1) (M.trans N) ∧ R n M (M.trans N)) :
    ∃ (F : ℕ → U ≃ₜ U) (M : U ≃ₜ U), F 0 = A ∧ (∀ n, V n (F n)) ∧
      (∀ n, R n (F n) (F (n+1))) ∧ Tendsto (fun n => pair (F n)) atTop (𝓝 (pair M)) := by
  let := UniformSpace.metricSpace (C(U,U) × C(U,U))
  have next (n : ℕ) (M : {M // V n M}) :
      ∃ B : {B // V (n+1) B}, R n M.val B.val ∧
        dist (pair M.val) (pair B.val) ≤ 1 * (1/2:ℝ)^n := by
    obtain ⟨d,_,pos,t⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    choose G s g r using fun i => step n _ M.property _ (pos i)
    have a := close_pairs (M := M.val) G t s
    have hp : 0 < 1 * (1/2:ℝ)^n := by positivity
    obtain ⟨i,hi⟩ := (a.eventually (ball_mem_nhds _ hp)).exists
    exact ⟨⟨_,g i⟩,r i,by rw [dist_comm]; exact (mem_ball.mp hi).le⟩
  choose B r d using next
  let F : ∀ n, {M // V n M} := Nat.rec ⟨A,start⟩ B
  have c : CauchySeq (fun n => pair (F n).val) :=
    cauchySeq_of_le_geometric (1/2) 1 (by norm_num) fun n => d n (F n)
  obtain ⟨q,tq⟩ := cauchySeq_tendsto_of_complete c
  obtain ⟨M,e⟩ := pair_limit tq
  exact ⟨fun n => (F n).val,M,rfl,fun n => (F n).property,fun n => r n (F n),by rw [e]; exact tq⟩

omit [NormedSpace ℝ U] [LocallyCompactSpace U] [SigmaCompactSpace U] [CompleteSpace U] in
theorem eval_limit {F : ℕ → U ≃ₜ U} {M : U ≃ₜ U}
    (t : Tendsto (fun n => pair (F n)) atTop (𝓝 (pair M))) (x : U) :
    Tendsto (fun n => F n x) atTop (𝓝 (M x)) :=
  (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp t.fst_nhds
    {x} (isCompact_singleton)).tendsto_at (mem_singleton x)

end
end Tame.PL

end
