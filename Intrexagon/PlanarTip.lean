module

public import Intrexagon.PlanePinch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def PlanarSeparation : Prop :=
  ∀ {u E X}, IsCompact E → IsPreconnected E → u ∈ E → (∃ v ∈ E, v ≠ u) →
    SoleTip X u → E ∩ X ⊆ {u} → ∀ ρ > 0,
      ∃ h : Z ≃ₜ Z, PL.Made h ∧ Supported h u ρ ∧ ∀ v ∈ E, h v ∉ X

theorem cutoff {l a c r : ℝ} (la : l < a) (cr : c < r) :
    ∃ s : ℝ → ℝ, Continuous s ∧ (∀ t, s t ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ Icc a c, s t = 1) ∧ ∀ t ∉ Ioo l r, s t = 0 := by
  let s (t : ℝ) := max 0 (min 1 (min ((t-l)/(a-l)) ((r-t)/(r-c))))
  refine ⟨s,by unfold s; fun_prop,fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,
    ?_,?_⟩
  · intro t m
    have v : 1 ≤ (t-l)/(a-l) := (one_le_div (sub_pos.mpr la)).mpr (sub_le_sub m.1 le_rfl)
    have w : 1 ≤ (r-t)/(r-c) := (one_le_div (sub_pos.mpr cr)).mpr (sub_le_sub_left m.2 _)
    unfold s
    rw [min_eq_left (le_min v w),max_eq_right zero_le_one]
  intro t n
  apply max_eq_left
  rcases le_or_gt t l with e|e
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (sub_nonneg.mpr la.le)))
  have k : r ≤ t := le_of_not_gt fun a => n ⟨e,a⟩
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) (sub_nonneg.mpr cr.le)))

theorem cylinder (p : PlanarSeparation) : CylinderSeparation := by
  intro u E X ec con hit more t meet l a c r la _ cr ρ pos
  obtain ⟨h,g,w,v⟩ := p ec con hit more t meet ρ pos
  obtain ⟨s,d,b,full,off⟩ := cutoff la cr
  obtain ⟨M,a,e⟩ := w.taper g pos d (fun x => (b x).1)
  refine ⟨M,⟨a,?_,?_,?_⟩,?_⟩
  · intro x
    rw [e,tube]
  · intro x n
    rw [e,tube,off _ n]
    simp [pinch]
  · intro x n
    rw [e,tube,w.pinch_fixed (by rw [abs_of_nonneg (b _).1]; exact (b _).2) n]
  intro x m z
  rw [e,tube,full _ m,pinch_one]
  exact v x.2 z

theorem repair_of_planar (p : PlanarSeparation) : TipRepair := repair_of_cylinder (cylinder p)

end
end Tame.Tip

end
