module

public import SweepRearGrowth
public import SweepThresholdLimit
public import ArrayEnds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Mixed.Sweep Metric Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

abbrev RearData := (Fin 6 → ℝ) × LineParam × (Fin 3 → Time)

theorem rear_diagonal (A : ScaleArray K L) {p : ℝ} (off : K.curve p ∉ A.J) :
    ∀ᶠ m in atTop, ∀ (v : ℕ → Fin 6 → ℝ) (u : Fin 6 → ℝ), Tendsto v atTop (𝓝 u) →
      (∀ n i, v n i ∈ Icc (0:ℝ) 2) →
      (∀ n, ∀ f ∈ uIcc (v n 2) (v n 3), K.curve f ∈ A.J) →
      (∀ n, ∃ b : LineParam, |increase K b (min (v n 2) (v n 3))
        (max (v n 2) (v n 3)-min (v n 2) (v n 3))| ≤ 2 * rate A.H m) →
      ∀ Y ∈ segment ℝ (K.curve (u 2)) (K.curve (u 3)),
        ∀ F ∈ K.curve '' uIcc (u 2) (u 3), K.curve p ∉ segment ℝ Y F := by
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let box := Icc (0 : Fin 6 → ℝ) (fun _ => 2)
  let good := {u : Fin 6 → ℝ | ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ A.J}
  have closed : IsClosed good :=
    isSeqClosed_iff_isClosed.mp fun _ _ h c => rear_limit c A.right_closed h
  let t (i : Fin 3) (q : RearData) := (q.2.2 i).val
  let a (q : RearData) := q.1 2
  let d (q : RearData) := q.1 3
  let X q := K.curve (a q + t 0 q • (d q - a q))
  let Y q := K.curve (a q) + t 1 q • (K.curve (d q) - K.curve (a q))
  let R q := Y q + t 2 q • (X q - Y q)
  have ct (i : Fin 3) : Continuous (t i) :=
    ((continuous_apply i).comp continuous_snd.snd).subtype_val
  have ca : Continuous a := (continuous_apply 2).comp continuous_fst
  have cd : Continuous d := (continuous_apply 3).comp continuous_fst
  have cx : Continuous X := K.continuous.comp (ca.add ((ct 0).smul (cd.sub ca)))
  have cy : Continuous Y := (K.continuous.comp ca).add
    ((ct 1).smul ((K.continuous.comp cd).sub (K.continuous.comp ca)))
  have cr : Continuous R := cy.add ((ct 2).smul (cx.sub cy))
  let bad := ((box ∩ good) ×ˢ (univ : Set (LineParam × (Fin 3 → Time)))) ∩
    {q | R q = K.curve p}
  have compact : IsCompact bad := ((isCompact_Icc.inter_right closed).prod isCompact_univ).inter_right
    (isClosed_eq cr continuous_const)
  let g (q : RearData) := increase K q.2.1 (min (a q) (d q))
    (max (a q) (d q) - min (a q) (d q))
  have cg : Continuous g := increase_cont continuous_snd.fst (ca.min cd) ((ca.max cd).sub (ca.min cd))
  have away : (0:ℝ) ∉ g '' bad := by
    rintro ⟨q,⟨⟨⟨_,arc⟩,_⟩,eq⟩,zero⟩
    let C := K.curve '' uIcc (a q) (d q)
    have cv : Convex ℝ C := by
      have h := convex_of_zero (sub_nonneg.mpr min_le_max)
        (K := K) (l := q.2.1) (t := min (a q) (d q)) zero
      rw [add_sub_cancel] at h
      exact h
    have x : X q ∈ C := by
      refine mem_image_of_mem _ ?_
      rw [← segment_eq_uIcc,segment_eq_image']
      exact ⟨_,(q.2.2 0).property,rfl⟩
    have y : Y q ∈ C := by
      apply cv.segment_subset (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc)
      rw [segment_eq_image']
      exact ⟨_,(q.2.2 1).property,rfl⟩
    apply off
    apply (show C ⊆ A.J from image_subset_iff.mpr arc)
    apply cv.segment_subset y x
    rw [segment_eq_image']
    exact ⟨_,(q.2.2 2).property,eq⟩
  obtain ⟨ε,he,inc⟩ := Metric.isOpen_iff.mp
    (compact.image cg).isClosed.isOpen_compl 0 away
  have lim : Tendsto (fun m => 2 * rate A.H m) atTop (𝓝 0) := by
    simpa using (rate_tendsto A.H).const_mul 2
  filter_upwards [lim.eventually_lt_const he] with m small v u cv bound arc growth
  have c := tendsto_pi_nhds.mp cv
  obtain ⟨b,hb⟩ := rear_growth_limit ((c 2).min (c 3)) ((c 2).max (c 3))
    (tendsto_const_nhds (x := 2 * rate A.H m)) growth
  have mem : u ∈ box := isClosed_Icc.mem_of_tendsto cv (Eventually.of_forall fun n =>
    ⟨fun i => (bound n i).1,fun i => (bound n i).2⟩)
  intro B hB F hF hit
  obtain ⟨f,hf,rfl⟩ := hF
  rw [← segment_eq_uIcc,segment_eq_image'] at hf
  rw [segment_eq_image'] at hB hit
  obtain ⟨r,hr,rfl⟩ := hf
  obtain ⟨s,hs,rfl⟩ := hB
  obtain ⟨j,hj,e⟩ := hit
  let q : RearData := (u,b,![⟨r,hr⟩,⟨s,hs⟩,⟨j,hj⟩])
  apply inc (show g q ∈ ball 0 ε from by
    rw [mem_ball,Real.dist_eq,sub_zero]; exact hb.trans_lt small)
  exact ⟨q,⟨⟨⟨mem,closed.mem_of_tendsto cv (Eventually.of_forall arc)⟩,mem_univ _⟩,e⟩,rfl⟩

end
end Tame.Ray.Box.ScaleArray

end
