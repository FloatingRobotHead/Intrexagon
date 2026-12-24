module

public import SweepTripleSample
public import RowBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split Metric
noncomputable section
variable {K : Knot}

private theorem axis_bound (K : Knot) {τ : ℝ} (ht : 0 < τ)
    {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ x : FrameBase τ,
      let v := vertices K 0 x
      d ≤ ‖longitudinal (v 0) (v 2) (v 3) (p m)‖ := by
  let F (q : ℝ × FrameBase τ) :=
    let v := vertices K 0 q.2
    ‖longitudinal (v 0) (v 2) (v 3) q.1‖
  have V (i : Fin 4) : Continuous (fun q : ℝ × FrameBase τ => vertices K 0 q.2 i) :=
    (continuous_apply _).comp ((vertices_continuous K 0).comp continuous_snd)
  have cv : Continuous F :=
    ((((continuous_const.sub continuous_fst).smul (V 2)).add (continuous_fst.smul (V 3))).sub (V 0)).norm
  have pos (x : FrameBase τ) (_ : x ∈ univ) : 0 < F (0,x) := by
    simpa only [F,longitudinal,sub_zero,one_smul,zero_smul,add_zero] using!
      norm_pos_iff.mpr (secant_nonzero K ht x.1)
  obtain ⟨d,hd,low⟩ := isCompact_univ.exists_forall_le'
    (cv.comp (continuous_const.prodMk continuous_id)).continuousOn pos
  have near : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ (univ : Set (FrameBase τ)), d/2 < F (r,x) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    exact fun x hx => (cv.tendsto (0,x)).eventually_const_lt ((half_lt_self hd).trans_le (low x hx))
  exact ⟨d/2,half_pos hd,(hp.eventually near).mono fun m h x => (h x (mem_univ _)).le⟩

variable {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

theorem longitudinal_bound :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ n k, ∀ z : (A.test m n k).S,
      let v := ((A.test m n k).base z).val
      d ≤ ‖longitudinal (v 0) (v 2) (v 3) (A.p m)‖ := by
  obtain ⟨d,hd,bound⟩ := axis_bound K (A.R 0).ht A.p_zero
  refine ⟨d,hd,?_⟩
  filter_upwards [bound] with m hm n k z
  have h := hm (atZero A.control.toSeries (cell m n k) z)
  dsimp only at h
  rw [atZero_vertices] at h
  exact h

theorem factor_bound (z : (A.test m n k).S) (i : Bool) :
    let v := ((A.test m n k).base z).val
    stationFactor (A.R 0).c (v 0) (v 2) (A.mark z i) ∈ Icc (1 + A.margin) A.upper := by
  exact A.factor_mem (A.clock6 z) ((A.raw_bounds z).1 i)

theorem factor_gap (z : (A.test m n k).S) (i : Bool) (lt : A.mark z i < A.mark z (!i)) :
    let v := ((A.test m n k).base z).val
    stationFactor (A.R 0).c (v 0) (v 2) (A.mark z i) + A.margin ≤
      stationFactor (A.R 0).c (v 0) (v 2) (A.mark z (!i)) := by
  have h := A.factor_apart (A.clock6 z) (A.sweep_gap z i)
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (A.factor_strictMono _ lt))] at h
  exact (le_sub_iff_add_le'.mp h)

end
end Tame.Ray.Box.ScaleArray.Sweep

end
