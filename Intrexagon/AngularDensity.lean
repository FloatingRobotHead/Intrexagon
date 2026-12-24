module

public import Intrexagon.AngularOrder
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {I V : Set ℝ}
  {U : Set Pt}
open MeasureTheory Metric Graph
variable {g : ℝ → ℝ}

def Zoom (I : Set ℝ) (x : ℝ) :=
  ∀ d : ℝ, ∀ V ∈ 𝓝 d, ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ z ∈ V, x + e*z ∈ I

theorem zoom (I : Set ℝ) (m : MeasurableSet I) :
    ∀ᵐ x, x ∈ I → Zoom I x := by
  rw [← ae_restrict_iff' m]
  have k : ∀ᵐ x ∂volume.restrict I, ∀ n : ℕ, ∀ w δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝[>] 0) →
      (∀ᶠ j in 𝓝[>] (0:ℝ), x ∈ closedBall (w j) ((n:ℝ)*δ j)) →
        (∀ᶠ j in 𝓝[>] (0:ℝ), (I ∩ closedBall (w j) (δ j)).Nonempty) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0,0}
      volume I (n:ℝ)] with x h w δ p v
    filter_upwards [(h w δ p v).eventually_ne one_ne_zero] with j u
    exact nonempty_of_measure_ne_zero fun f => u (by rw [f,ENNReal.zero_div])
  filter_upwards [k] with x b d V h
  obtain ⟨r,pr,s⟩ := nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨n,en⟩ := exists_nat_gt (|d|/r)
  have e := (div_lt_iff₀ pr).mp en
  have l : Tendsto (fun j => j*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const r,?_⟩
    filter_upwards [self_mem_nhdsWithin] with j hj using mul_pos hj pr
  have u : ∀ᶠ j in 𝓝[>] (0:ℝ), x ∈ closedBall (x+j*d) ((n:ℝ)*(j*r)) := by
    filter_upwards [self_mem_nhdsWithin] with j p
    change 0 < j at p
    rw [mem_closedBall,Real.dist_eq,abs_sub_comm,add_sub_cancel_left,abs_mul,abs_of_pos p]
    linarith only [mul_lt_mul_of_pos_left e p]
  filter_upwards [self_mem_nhdsWithin,b n _ _ l u] with j p ⟨y,my,a⟩
  change 0 < j at p
  refine ⟨(y-x)/j,s ?_,by rwa [mul_div_cancel₀ _ p.ne',add_sub_cancel]⟩
  rw [mem_closedBall,Real.dist_eq,div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  rw [mem_closedBall,Real.dist_eq] at a
  rwa [← sub_add_eq_sub_sub, mul_comm r j]

def Footprint (J : Camera) (K : Knot) (t : ℝ) (g : ℝ → ℝ) (V : Set ℝ) :=
  {x | ∃ u ∈ V, proj J K t u = (x,g x)}

theorem footprint_compact (h : Continuous g) (c : IsCompact I)
    (n : ∀ u ∈ I, depth J K t u ≠ 0) : IsCompact (Footprint J K t g I) := by
  have e : Footprint J K t g I = Prod.fst ''
      ((proj J K t '' I) ∩ {z : Pt | z.2 = g z.1}) := by
    ext x
    constructor
    · rintro ⟨i,m,v⟩
      exact ⟨(x,g x),⟨⟨i,m,v⟩,rfl⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨⟨u,m,e⟩,q⟩,rfl⟩
    exact ⟨u,m,e.trans (Prod.ext rfl q)⟩
  rw [e]
  exact ((c.image_of_continuousOn (show ContinuousOn (proj J K t) I from
    fun _ m => (angle_ct (n _ m)).continuousWithinAt)).inter_right
    (isClosed_eq continuous_snd (h.comp continuous_fst))).image continuous_fst

structure Refined (J : Camera) (K : Knot) (t : ℝ) (g : ℝ → ℝ) (x : ℝ) : Prop where
  diff : DifferentiableAt ℝ g x
  lift : ∀ i, depth J K t i ≠ 0 → proj J K t i = (x,g x) →
    ∀ V ∈ 𝓝 i, Zoom (Footprint J K t g V) x

theorem refined_dense (J : Camera) (K : Knot) (t : ℝ) {M}
    (h : LipschitzWith M g) : Dense {x | Refined J K t g x} := by
  have a : ∀ᵐ x : ℝ, ∀ b : BoxCode, (∀ i ∈ Graph.times b, depth J K t i ≠ 0) →
      x ∈ Footprint J K t g (Graph.times b) → Zoom (Footprint J K t g (Graph.times b)) x := by
    refine ae_all_iff.mpr fun b => ?_
    by_cases n : ∀ i ∈ Graph.times b, depth J K t i ≠ 0
    · filter_upwards [zoom _ (footprint_compact h.continuous
        (show IsCompact (Graph.times b) from isCompact_Icc) n).measurableSet] with x u _ using u
    exact Eventually.of_forall fun _ m => (n m).elim
  apply Measure.dense_of_ae (μ := volume)
  filter_upwards [a,h.ae_differentiableAt_real] with x v d
  refine ⟨d,?_⟩
  intro i ni ei V m
  obtain ⟨b,u,s⟩ := inner_box (inter_mem m ((depth_ct J K t).continuousAt.eventually_ne ni))
  have l := s.trans interior_subset
  have f := v b (fun _ z => (l z).2) ⟨i,mem_of_mem_nhds u,ei⟩
  intro r U mu
  filter_upwards [f r U mu] with t ⟨y,my,j,mj,eq⟩ using ⟨y,my,j,(l mj).1,eq⟩

end
end Tame.Angle

end
