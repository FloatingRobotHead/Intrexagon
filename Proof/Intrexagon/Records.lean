module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology MeasureTheory MeasureTheory.Measure Metric
open scoped Pointwise NNReal
noncomputable section

variable {g : ℝ → ℝ} {a b : ℝ} {C : ℝ≥0}

def records (g : ℝ → ℝ) (a b : ℝ) :=
  Icc a b ∩ (g ⁻¹' Icc (g a) (g b) ∩
    ⋂ y ∈ Icc a b, ({x | x ≤ y} ∪ {x | g y ≤ g x}))

theorem records_compact (c : Continuous g) : IsCompact (records g a b) := by
  apply isCompact_Icc.inter_right
  refine (isClosed_Icc.preimage c).inter (isClosed_biInter fun y _ => ?_)
  exact (isClosed_le continuous_id continuous_const).union (isClosed_le continuous_const c)

theorem records_mono : MonotoneOn g (records g a b) := by
  intro x hx y hy l
  rcases l.eq_or_lt with rfl|s
  · exact le_rfl
  exact (mem_iInter₂.mp hy.2.2 x hx.1).resolve_left s.not_ge

theorem records_full (h : a ≤ b) (c : Continuous g) :
    Icc (g a) (g b) ⊆ g '' records g a b := by
  intro v hv
  obtain ⟨u,mu,e⟩ := intermediate_value_Icc h c.continuousOn hv
  let E := Icc a b ∩ {x | g x = v}
  have cp : IsCompact E := isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  obtain ⟨x,⟨m,q⟩,low⟩ := cp.exists_isLeast ⟨u,mu,e⟩
  change g x = v at q
  refine ⟨x,⟨m,?_,mem_iInter₂.mpr ?_⟩,q⟩
  · exact (show g x ∈ Icc (g a) (g b) by rwa [q])
  intro y my
  by_cases l : x ≤ y
  · exact Or.inl l
  right
  change g y ≤ g x
  rw [q]
  by_contra! high
  obtain ⟨w,mw,gw⟩ := intermediate_value_Icc my.1 c.continuousOn
    (show v ∈ Icc (g a) (g y) from ⟨hv.1,high.le⟩)
  exact l ((low (show w ∈ E from ⟨⟨mw.1,mw.2.trans my.2⟩,gw⟩)).trans mw.2)

theorem records_pos (l : LipschitzWith C g) (h : a ≤ b) (p : g a < g b) :
    0 < volume (records g a b) := by
  by_contra! bad
  have ub := l.hausdorffMeasure_image_le (d := 1) zero_le_one (records g a b)
  rw [hausdorffMeasure_real,nonpos_iff_eq_zero.mp bad,mul_zero] at ub
  have high : 0 < volume (Icc (g a) (g b)) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr p)
  exact high.not_ge ((measure_mono (records_full h l.continuous)).trans ub)

variable {X : Type} [MetricSpace X] {D : Set X} {f : X → ℝ}

def Repeats (D : Set X) (f : X → ℝ) (x : X) :=
  ∀ U ∈ 𝓝 x, ∀ᶠ d in 𝓝 (0:ℝ), ∃ i ∈ D ∩ U, ∃ j ∈ D ∩ U, f i - f j = d

theorem repeated_lift (cp : IsCompact D) (cf : ContinuousOn f D)
    (pos : 0 < volume (f '' D)) : ∃ x ∈ D, Repeats D f x := by
  by_contra! bad
  apply pos.ne'
  refine cp.induction_on (p := fun S => volume (f '' S) = 0) (by simp)
    (fun _ _ sub => measure_mono_null (image_mono sub))
    (fun _ _ s t => by rw [image_union]; exact measure_union_null s t) ?_
  intro x hx
  by_contra! no
  apply bad x hx
  intro U hu
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp hu
  let E := D ∩ closedBall x r
  have ne := no E (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds x hr)))
  have c : IsCompact (f '' E) :=
    (cp.inter_right isClosed_closedBall).image_of_continuousOn (cf.mono inter_subset_left)
  have e := sub_mem_nhds_zero_of_addHaar_pos volume _ c.measurableSet (pos_of_ne_zero ne)
  filter_upwards [e] with d m
  obtain ⟨_,⟨i,mi,rfl⟩,_,⟨j,mj,rfl⟩,eq⟩ := Set.mem_sub.mp m
  exact ⟨i,⟨mi.1,sub mi.2⟩,j,⟨mj.1,sub mj.2⟩,eq⟩

end
end Tame.Graph

end
