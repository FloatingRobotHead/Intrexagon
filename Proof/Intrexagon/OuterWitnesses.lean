module

public import Intrexagon.ThreeHeights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Topology Filter TopologicalSpace Metric Chord
noncomputable section

theorem exterior_witnesses {I : Set ℝ} {f : ℝ → Pt} (c : ContinuousOn f I)
    (H : Set Pt) (u : Pt) {ρ : ℝ} (p : 0 < ρ) :
    ∃ D : Set Pt, IsCompact D ∧ D ⊆ closedBall u ρ ∧ (∀ v ∈ D, v ∈ H → v = u) ∧
      ∀ x ∈ I, f x = u → (∃ᶠ s in 𝓝[I] x, f s ∉ H) →
        ∃ᶠ s in 𝓝[I] x, f s ∈ D ∧ f s ∉ H := by
  obtain ⟨B,k,_,base⟩ := exists_countable_basis ℝ
  obtain ⟨V,v,_⟩ := base.mem_nhds_iff.mp (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0:ℝ))
  obtain ⟨W,rfl⟩ := k.exists_eq_range ⟨V,v⟩
  obtain ⟨r,_,pr,tr⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let P (n : ℕ) (s : ℝ) := s ∈ W n ∧ s ∈ I ∧ f s ∉ H ∧ f s ∈ ball u (min ρ (r n))
  have each (n) : ∃ z : Pt, z ∈ ball u (min ρ (r n)) ∧ (z ∈ H → z = u) ∧
      ((∃ s, P n s) → ∃ s, P n s ∧ f s = z) := by
    by_cases m : ∃ s, P n s
    · obtain ⟨s,ms⟩ := m
      exact ⟨f s,ms.2.2.2,fun h => (ms.2.2.1 h).elim,fun _ => ⟨s,ms,rfl⟩⟩
    exact ⟨u,mem_ball_self (lt_min p (pr n)),fun _ => rfl,fun h => (m h).elim⟩
  choose z a b g using each
  have lim : Tendsto z atTop (𝓝 u) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [tr.eventually (gt_mem_nhds e)] with n h using
      (mem_ball.mp (a n)).trans ((min_le_right _ _).trans_lt h)
  refine ⟨insert u (range z),lim.isCompact_insert_range,?_,?_,?_⟩
  · rintro _ (rfl|⟨n,rfl⟩)
    · exact mem_closedBall_self p.le
    exact ball_subset_closedBall (ball_subset_ball (min_le_left _ _) (a n))
  · rintro _ (rfl|⟨n,rfl⟩) e
    · rfl
    exact b n e
  intro x mx eq freq
  rw [frequently_nhdsWithin_iff]
  apply frequently_iff.mpr
  intro U nh
  obtain ⟨_,⟨n,rfl⟩,m,sub⟩ := base.mem_nhds_iff.mp nh
  have nb : ball u (min ρ (r n)) ∈ 𝓝 (f x) := by rw [eq]; exact ball_mem_nhds _ (lt_min p (pr n))
  obtain ⟨s,out,v,i,d⟩ := (freq.and_eventually
    (inter_mem (mem_nhdsWithin_of_mem_nhds ((base.isOpen (mem_range_self n)).mem_nhds m))
      (inter_mem self_mem_nhdsWithin ((c x mx).eventually nb)))).exists
  obtain ⟨y,⟨l,k,o,_⟩,e⟩ := g n ⟨s,v,i,out,d⟩
  exact ⟨y,sub l,⟨.inr ⟨n,e.symm⟩,o⟩,k⟩

end
end Tame.Graph

end
