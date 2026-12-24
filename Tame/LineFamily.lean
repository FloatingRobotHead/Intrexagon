module

public import Tame.KnotRay
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray
open Metric Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section

def axisLine (A n : Space) := {x | x - A ∈ Submodule.span ℝ {n}}

theorem axisLine_closed (A n : Space) : IsClosed (axisLine A n) :=
  (Submodule.span ℝ {n}).isClosed_of_finiteDimensional.preimage
    (continuous_id.sub continuous_const)

theorem axisLine_nonempty (A n : Space) : (axisLine A n).Nonempty :=
  ⟨A,by simp [axisLine]⟩

theorem axis_distance (A n x : Space) (hn : ‖n‖ = 1) :
    infDist x (axisLine A n) = ‖x - A - ⟪x-A,n⟫ • n‖ := by
  let U := Submodule.span ℝ {n}
  have shift : Isometry (fun z : Space => z-A) :=
    Isometry.of_dist_eq fun x y => by simp [dist_eq_norm]
  have e : (fun z : Space => z-A) '' axisLine A n = (U : Set Space) :=
    Set.image_preimage_eq _ (fun v => ⟨v+A,add_sub_cancel_right v A⟩)
  rw [← infDist_image shift,e,← U.dist_starProjection_eq_infDist,dist_eq_norm]
  rw [Submodule.starProjection_unit_singleton ℝ hn,real_inner_comm]

theorem half_turn {f : ℝ → ℝ} {a : ℝ} (cf : Continuous f) (p : 0 < a) (e : f (a+a) = f 0) :
    ∃ t ∈ Icc 0 a, f t = f (t+a) := by
  have c : Continuous (fun t => f (t+a)) := cf.comp (continuous_id.add continuous_const)
  rcases le_total (f 0) (f a) with le|le
  · exact isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le)
      cf.continuousOn c.continuousOn (by simpa using le) (e.trans_le le)
  exact isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.mpr p.le) (left_mem_Icc.mpr p.le)
    cf.continuousOn c.continuousOn (le.trans_eq e.symm) (by simpa using le)

theorem off_axis (K : Knot) (A n : Space) (hn : ‖n‖ = 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, K.curve s ∉ axisLine A n := by
  by_contra! all
  let f (s : ℝ) := ⟪K.curve s - A,n⟫
  have cf : Continuous f := (K.continuous.sub continuous_const).inner continuous_const
  have eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : K.curve s - A = f s • n := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (all s hs)
    unfold f
    rw [← hc,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    simp
  have close : f (1/2+1/2) = f 0 := by
    have e : K.curve 1 = K.curve 0 := by simpa using K.periodic 0
    norm_num [f,e]
  obtain ⟨s,⟨a,b⟩,e⟩ := half_turn cf (by norm_num) close
  exact knot_distinct K (show s < s+1/2 by linarith) (by linarith)
    (sub_left_inj.mp ((eq s ⟨a,by linarith⟩).trans
      ((congrArg (fun y : ℝ => y • n) e).trans (eq _ ⟨by linarith,by linarith⟩).symm)))

abbrev LineParam := Time × sphere (0 : Space) 1

def through (K : Knot) (l : LineParam) := axisLine (K.curve l.1) l.2

theorem unit_dir (l : LineParam) : ‖l.2.val‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using l.2.property

theorem continuous_axis_dist {X : Type*} [TopologicalSpace X] {a n y : X → Space}
    (ca : Continuous a) (cn : Continuous n) (unit : ∀ x, ‖n x‖ = 1) (cy : Continuous y) :
    Continuous (fun x => infDist (y x) (axisLine (a x) (n x))) := by
  simp_rw [fun x => axis_distance (a x) (n x) (y x) (unit x)]
  have cc := ((cy.sub ca).sub (((cy.sub ca).inner (𝕜 := ℝ) cn).smul cn)).norm
  simpa only [Pi.sub_apply,Pi.smul_apply] using! cc

theorem line_normalization (K : Knot) :
    Continuous (fun p : LineParam × ℝ => lineCoordinate K.curve (through K p.1) p.2) := by
  have c : Continuous (fun p : LineParam × ℝ => lineMass K.curve (through K p.1) p.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun l s => infDist (K.curve s) (through K l)) (μ := MeasureTheory.volume) (a₀ := 0)
      (continuous_axis_dist (K.continuous.comp continuous_fst.fst.subtype_val)
        continuous_fst.snd.subtype_val (fun p => unit_dir p.1) (K.continuous.comp continuous_snd))
  unfold lineCoordinate
  apply Continuous.div c
  · have h := c.comp (show Continuous (fun p : LineParam × ℝ => (p.1,(1 : ℝ))) from
      continuous_fst.prodMk continuous_const)
    simpa only [Function.comp_def] using h
  intro p
  exact (lineMass_pos K.continuous (L := through K p.1) (axisLine_closed _ _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir p.1))).ne'

theorem line_add_one (K : Knot) (l : LineParam) (t : ℝ) :
    lineCoordinate K.curve (through K l) (t+1) =
      lineCoordinate K.curve (through K l) t + 1 := by
  let d (s : ℝ) := infDist (K.curve s) (through K l)
  have c : Continuous d := (continuous_infDist_pt _).comp K.continuous
  have per (s) : d (s+1) = d s := by simp only [d,K.periodic s]
  have eq := primitive_sub c 1 (t+1)
  have trans := intervalIntegral.integral_comp_add_right (a := 0) (b := t) d 1
  simp only [per,zero_add] at trans
  rw [← trans] at eq
  change primitive d (t+1) - primitive d 1 = primitive d t at eq
  have pos : 0 < primitive d 1 := lineMass_pos K.continuous (axisLine_closed _ _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))
  change primitive d (t+1) / primitive d 1 = primitive d t / primitive d 1 + 1
  rw [sub_eq_iff_eq_add.mp eq,add_div,div_self pos.ne']

theorem gap_faces (K : Knot) {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      ∀ (l : LineParam) (t : ℝ), t ∈ Icc (0:ℝ) 2 →
      ∀ (h : ℝ), h ∈ Icc (0:ℝ) 1 → ∀ c ∈ Icc (3/4 : ℝ) (5/4),
      let g := lineCoordinate K.curve (through K l) (t+h) -
        lineCoordinate K.curve (through K l) t
      (h ≤ δ → g*c < lo) ∧ (1-δ ≤ h → hi < g*c) := by
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := LineParam × Icc (0:ℝ) 2 × Icc (3/4:ℝ) (5/4)
  let g (h : ℝ) (x : X) :=
    (lineCoordinate K.curve (through K x.1) (x.2.1.val+h) -
      lineCoordinate K.curve (through K x.1) x.2.1.val) * x.2.2.val
  have cg {f : ℝ × X → ℝ} (cf : Continuous f) : Continuous (fun x => g (f x) x.2) := by
    have l : Continuous (fun x : ℝ × X => x.2.1) := continuous_snd.fst
    have t : Continuous (fun x : ℝ × X => x.2.2.1.val) := continuous_snd.snd.fst.subtype_val
    exact (((line_normalization K).comp (l.prodMk (t.add cf))).sub
      ((line_normalization K).comp (l.prodMk t))).mul continuous_snd.snd.snd.subtype_val
  have near : ∀ᶠ h in 𝓝 (0:ℝ), ∀ x ∈ (univ : Set X), g h x < lo ∧ hi < g (1-h) x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    refine ((cg continuous_fst).continuousAt.eventually_lt_const ?_).and
      ((cg (continuous_const.sub continuous_fst)).continuousAt.eventually_const_lt ?_)
    · simpa [g] using pos
    simpa [g,line_add_one] using small.trans_le (show 3/4 ≤ x.2.2.val from x.2.2.property.1)
  obtain ⟨δ,hd,all⟩ := nhdsGE_basis_Icc.mem_iff.mp
    (nhdsWithin_le_nhds (s := Ici 0) (inter_mem (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)) near))
  refine ⟨δ,hd,(all (right_mem_Icc.mpr hd.le)).1,?_⟩
  intro l t ht h hh c hc
  let x : X := (l,⟨t,ht⟩,⟨c,hc⟩)
  refine ⟨fun low => ((all ⟨hh.1,low⟩).2 x (mem_univ _)).1,fun high => ?_⟩
  have h' := ((all ⟨sub_nonneg.mpr hh.2,sub_le_comm.mp high⟩).2 x (mem_univ _)).2
  rw [sub_sub_cancel] at h'
  exact h'

end
end Tame.Ray

end
