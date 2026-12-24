module

public import MarkerIntervals

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology
noncomputable section
variable {K : Knot} {p : Fin 5 → ℝ} {i j k : Fin 5} {H : Space →ₗ[ℝ] ℝ}
    {d : ℝ} {M N : Space}

theorem StrictAt.new_marker (st : StrictAt (K.curve ∘ p) M)
    (plane : ∀ b, H (K.curve (p b)) = d) (off : H N ≠ d) : StrictAt (K.curve ∘ p) N :=
  ⟨st.1,frame_of_height (E := K.curve (p 0)) (F := K.curve (p 2))
    (G := K.curve (p 3)) (n := M-K.curve (p 0)) st.2 (plane 0) (plane 2) (plane 3) off⟩

theorem marker_windows (ord : FiveOrder p)
    (inter : ∀ b, b ≠ k → b ≠ i → b ≠ j → ∀ᶠ t in 𝓝 (p b), H (K.curve t) = d) :
    ∃ r : ℝ, 0 < r ∧ ∀ b, b ≠ k → 2*r < dist (p b) (p k) ∧
      (b ≠ i → b ≠ j → ∀ x, dist x (p b) < r → H (K.curve x) = d) := by
  have inj : Function.Injective p :=
    ord.elim (fun h => h.1.injective) (fun h => h.1.injective)
  have ev : ∀ᶠ r : ℝ in 𝓝 0, ∀ b, b ≠ k → 2*r < dist (p b) (p k) ∧
      (b ≠ i → b ≠ j → ∀ x, dist x (p b) < r → H (K.curve x) = d) := by
    refine eventually_all.mpr fun b => ?_
    by_cases bk : b = k
    · exact Eventually.of_forall fun _ e => (e bk).elim
    have pos := dist_pos.mpr (inj.ne bk)
    have near : ∀ᶠ r : ℝ in 𝓝 0, 2*r < dist (p b) (p k) := by
      filter_upwards [gt_mem_nhds (half_pos pos)] with r h
      linarith
    by_cases bi : b = i
    · exact near.mono fun _ h _ => ⟨h,fun e => (e bi).elim⟩
    by_cases bj : b = j
    · exact near.mono fun _ h _ => ⟨h,fun _ e => (e bj).elim⟩
    obtain ⟨δ,hd,fit⟩ := Metric.eventually_nhds_iff.mp (inter b bk bi bj)
    filter_upwards [near,gt_mem_nhds hd] with r h hr _
    exact ⟨h,fun _ _ _ hx => fit (hx.trans hr)⟩
  obtain ⟨r,win,pos⟩ := ((ev.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from
    nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact ⟨r,pos,win⟩

theorem side_when_far {u v t x r : ℝ}
    (hu : dist u t < r) (hv : dist v t < r) (far : ¬ dist x t < r) :
    (u < x ↔ v < x) := by
  rw [Real.dist_eq,abs_lt] at hu hv
  rw [Real.dist_eq,abs_lt,not_and_or] at far
  rcases far with lo|hi <;> constructor <;> intro <;> linarith

theorem matching_side {u x : ℝ} (ne : u ≠ x) :
    {v : ℝ | v < x ↔ u < x} ∈ 𝓝 u := by
  rcases ne.lt_or_gt with lt|gt
  · exact Filter.mem_of_superset (gt_mem_nhds lt) fun _ h => iff_of_true h lt
  · exact Filter.mem_of_superset (lt_mem_nhds gt) fun _ h =>
      iff_of_false (not_lt_of_ge (le_of_lt h)) (not_lt_of_ge gt.le)

end
end Tame.Triangle

end
