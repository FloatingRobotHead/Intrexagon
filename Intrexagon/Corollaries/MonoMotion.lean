module

public import Intrexagon.MainTheorem
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Topology.Order.Compact


/-!
# Curvature and hull preliminaries

This module collects the following parts of the argument:
- AngleChain
- Frames
- OrderEnvelope
- MonoMotion
-/

/-! ## Angle Chain -/

section
-- BEGIN ORIGINAL: AngleChain


@[expose] public section
namespace Tame.Curvature
open InnerProductGeometry Real
open scoped NNReal
noncomputable section
abbrev Form := Space →ₗ[ℝ] ℝ

lemma splitAngle {v w r : Space} {a b h : ℝ} (ha : 0≤a) (hb : 0≤b) (hh : 0<h)
    (hr : r≠0) (e : h • r = a • v + b • w) :
    angle v w = angle v r + angle r w := by
  apply angle_eq_angle_add_add_angle_add_of_mem_span hr
  have mem : (⟨h,hh.le⟩ : ℝ≥0) • r ∈ Submodule.span ℝ≥0 {v,w} :=
    Submodule.mem_span_pair.mpr ⟨⟨a,ha⟩,⟨b,hb⟩,e.symm⟩
  let h' : ℝ≥0 := ⟨h,hh.le⟩
  have nz : h' ≠ 0 := fun eq => hh.ne' (congrArg (fun t : ℝ≥0 => (t:ℝ)) eq)
  exact (Submodule.smul_mem_iff (Submodule.span ℝ≥0 {v,w}) nz).mp mem

lemma roundChain {r i j k : Space} {a b c h : ℝ} (a0 : 0<a) (b0 : 0<b)
    (c0 : 0<c) (h0 : 0<h) (rel : h • (-r) = a • i + b • j + c • k)
    (F G : Form) (fi : F i=0) (fj : F j=0) (fk : F k ≠ 0)
    (gi : G i=0) (gj : G j ≠ 0) (iz : i≠0) :
    2*π < angle r i + angle i j + angle j k + angle k r := by
  let m := a • i + b • j
  have fm : F m = 0 := by simp [m,fi,fj]
  have gm : G m ≠ 0 := by simp [m,gi,b0.ne',gj,smul_eq_mul]
  have mz : m ≠ 0 := by intro z; exact gm (by rw [z,map_zero])
  have fr : F r ≠ 0 := by
    intro z
    have e := congrArg F rel
    simp [fi,fj,z,c0.ne',fk,smul_eq_mul] at e
  have rz : r≠0 := by intro z; exact fr (by rw [z,map_zero])
  have split1 := splitAngle a0.le b0.le zero_lt_one mz (by rw [one_smul] : (1:ℝ) • m = a • i + b • j)
  have split2 := splitAngle zero_le_one c0.le h0 (neg_ne_zero.mpr rz)
    (by simpa only [one_smul] using rel : h • (-r) = (1:ℝ) • m + c • k)
  have strict : angle r m < angle r i + angle i m := by
    refine (angle_le_angle_add_angle _ _ _).lt_of_ne ?_
    intro eq
    rcases (angle_eq_angle_add_angle_iff iz).mp eq with pi|mem
    · obtain ⟨_,l,hl,eq⟩ := angle_eq_pi_iff.mp pi
      apply (mul_ne_zero hl.ne fr)
      simpa [eq,smul_eq_mul] using fm
    obtain ⟨l,n,e⟩ := Submodule.mem_span_pair.mp mem
    have f := congrArg F e
    simp only [map_add,NNReal.smul_def,map_smul,smul_eq_mul,fm,fi,mul_zero,add_zero] at f
    have l0 : (l:ℝ)=0 := (mul_eq_zero.mp f).resolve_right fr
    have g := congrArg G e
    simp only [map_add,NNReal.smul_def,map_smul,smul_eq_mul,gi,l0,zero_mul,zero_add] at g
    have n0 : (n:ℝ)=0 := (mul_eq_zero.mp g).resolve_right gm
    apply iz
    simpa [NNReal.smul_def,l0,n0] using e.symm
  have weak := angle_le_angle_add_angle m j k
  rw [angle_neg_right,angle_neg_left,angle_comm m r,angle_comm r k] at split2
  linarith
end
end Tame.Curvature
-- END ORIGINAL: AngleChain
end
end

/-! ## Frames -/

section
-- BEGIN ORIGINAL: Frames


@[expose] public section
namespace Tame.Hull
abbrev Six := Fin 6 → Space
def Order6 (f : Fin 6 → Fin 6) : Prop :=
  (∀ i, f i = i + f 0) ∨ (∀ i, f i = -i + f 0)
end Tame.Hull
-- END ORIGINAL: Frames
end
end

/-! ## Order Envelope -/

section
-- BEGIN ORIGINAL: OrderEnvelope


@[expose] public section

/-!
# A continuous modulus for one-sided constraints on compact data

Given f ≥ 0 with f = 0 implying g ≤ 0, we bound g by a continuous
nondecreasing function of f vanishing at zero. Each point contributes
a truncated linear ramp. Its amplitude vanishes at a zero denominator.
-/
namespace Tame.PairArc
open Set Filter Topology
noncomputable section
variable {A : Type*} [TopologicalSpace A]

private def ramp (f g : A → ℝ) (r : ℝ) (a : A) :=
  max (g a) 0 * min (1:ℝ) (max r 0 / f a)

private theorem ramp_cont {f g : A → ℝ} (cf : Continuous f) (cg : Continuous g)
    (nn : ∀ a, 0 ≤ f a) (zero : ∀ a, f a = 0 → g a ≤ 0) :
    Continuous (Function.uncurry (ramp f g)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases eq : f p.2 = 0
  · have lim : Tendsto (fun q : ℝ × A => max (g q.2) 0) (𝓝 p) (𝓝 0) := by
      have h := ((cg.comp (@continuous_snd ℝ A _ _)).max (continuous_const (y := (0:ℝ)))).continuousAt (x := p)
      simpa only [ContinuousAt,Function.comp_apply,max_eq_right (zero _ eq)] using h
    unfold ContinuousAt
    change Tendsto _ _ (𝓝 (ramp f g p.1 p.2))
    rw [show ramp f g p.1 p.2 = 0 by simp [ramp,eq]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
    · intro q
      exact mul_nonneg (le_max_right _ _) (le_min zero_le_one
        (div_nonneg (le_max_right _ _) (nn _)))
    · intro q
      exact mul_le_of_le_one_right (le_max_right _ _) (min_le_left _ _)
  exact ((cg.continuousAt.comp continuousAt_snd).max continuousAt_const).mul
    (continuousAt_const.min ((continuousAt_fst.max continuousAt_const).div
      (cf.continuousAt.comp continuousAt_snd) eq))

theorem continuous_majorant [CompactSpace A] [Nonempty A] {f g : A → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (nn : ∀ a, 0 ≤ f a) (zero : ∀ a, f a = 0 → g a ≤ 0) :
    ∃ w : ℝ → ℝ, Continuous w ∧ Monotone w ∧ w 0 = 0 ∧ ∀ a, g a ≤ w (f a) := by
  let w (r : ℝ) := sSup (ramp f g r '' univ)
  have c := ramp_cont cf cg nn zero
  have b (r) : BddAbove (ramp f g r '' univ) :=
    (isCompact_univ.image (c.comp (continuous_const.prodMk continuous_id))).bddAbove
  refine ⟨w,isCompact_univ.continuous_sSup (f := ramp f g) c,?_,?_,?_⟩
  · intro r s rs
    refine csSup_le (univ_nonempty.image _) ?_
    rintro _ ⟨a,_,rfl⟩
    refine le_trans ?_ (le_csSup (b s) (mem_image_of_mem _ (mem_univ a)))
    exact mul_le_mul_of_nonneg_left (min_le_min_left _
      (div_le_div_of_nonneg_right (max_le_max rs le_rfl) (nn _))) (le_max_right _ _)
  · have h : ramp f g 0 = fun _ => (0:ℝ) := by funext a; simp [ramp]
    simp [w,h]
  · intro a
    refine le_trans ?_ (le_csSup (b (f a)) (mem_image_of_mem _ (mem_univ a)))
    rcases (nn a).eq_or_lt with e|lt
    · simpa [ramp,e.symm] using zero a e.symm
    simp [ramp,max_eq_left lt.le,div_self lt.ne']

end
end Tame.PairArc
-- END ORIGINAL: OrderEnvelope
end
end

/-! ## Mono Motion -/

section
-- BEGIN ORIGINAL: MonoMotion


@[expose] public section

/-!
# Monotone changes in each vertical line

For each fixed horizontal coordinate, adding a nondecreasing function to
the height gives an increasing homeomorphism of the line. The inverse
varies continuously with the line and the time of the change.
-/
namespace Tame.PairArc
open Set Filter Topology

theorem Motion.symm {S T : Set E} (h : Motion S T) : Motion T S := by
  obtain ⟨H,c,d,e,f⟩ := h
  refine ⟨fun t => (H t).symm,d,c,?_,?_⟩
  · intro x
    exact (H 0).injective (((H 0).apply_symm_apply x).trans (e x).symm)
  rw [← f,image_image,show (fun x => (H 1).symm (H 1 x)) = id from
    funext (H 1).symm_apply_apply,image_id]

theorem add_mono_motion (B : E → ℝ) (c : Continuous B)
    (m : ∀ z : ℂ, Monotone (fun x : ℝ => B (x,z))) (S : Set E) :
    Motion S ((fun p : E => (p.1 + B p, p.2)) '' S) := by
  let f (t : Time) (z : ℂ) (x : ℝ) := x + t.val * B (x,z)
  have inc (t : Time) (z : ℂ) : StrictMono (f t z) := by
    intro x y h
    exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (m z h.le) t.property.1)
  have sur (t : Time) (z : ℂ) (y : ℝ) : ∃ x, f t z x = y := by
    let a := y - t.val * B (0,z)
    apply intermediate_value_univ (min 0 a) (max 0 a) (show Continuous (f t z) by
      unfold f
      fun_prop)
    constructor
    · exact (add_le_add (min_le_right (0:ℝ) a)
        (mul_le_mul_of_nonneg_left (m z (min_le_left 0 a)) t.property.1)).trans_eq
          (sub_add_cancel _ _)
    · exact (sub_add_cancel y (t.val * B (0,z))).symm.trans_le
        (add_le_add (le_max_right (0:ℝ) a)
          (mul_le_mul_of_nonneg_left (m z (le_max_left 0 a)) t.property.1))
  choose g hg using sur
  have e (t : Time) (z : ℂ) (x : ℝ) : g t z (f t z x) = x :=
    (inc t z).injective (hg t z _)
  have cf (a : ℝ) : Continuous fun q : Time × E => f q.1 q.2.2 a := by
    unfold f
    fun_prop
  have cy : Continuous fun q : Time × E => q.2.1 := continuous_snd.fst
  have cg : Continuous fun q : Time × E => g q.1 q.2.2 q.2.1 := by
    refine continuous_iff_continuousAt.mpr fun q => tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      have h : f q.1 q.2.2 a < q.2.1 := (inc q.1 q.2.2 ha).trans_eq (hg _ _ _)
      filter_upwards [(cf a).continuousAt.eventually_lt cy.continuousAt h] with p hp
      exact (inc p.1 p.2.2).lt_iff_lt.mp (hp.trans_eq (hg _ _ _).symm)
    · intro a ha
      have h : q.2.1 < f q.1 q.2.2 a := (hg q.1 q.2.2 q.2.1).symm.trans_lt (inc _ _ ha)
      filter_upwards [cy.continuousAt.eventually_lt (cf a).continuousAt h] with p hp
      exact (inc p.1 p.2.2).lt_iff_lt.mp ((hg _ _ _).trans_lt hp)
  let F (t : Time) (p : E) : E := (f t p.2 p.1,p.2)
  let G (t : Time) (p : E) : E := (g t p.2 p.1,p.2)
  have cF : Continuous (fun q : Time × E => F q.1 q.2) := by unfold F f; fun_prop
  have cG : Continuous (fun q : Time × E => G q.1 q.2) := cg.prodMk continuous_snd.snd
  let H (t : Time) : E ≃ₜ E := {
    toFun := F t
    invFun := G t
    left_inv := fun p => Prod.ext (e t p.2 p.1) rfl
    right_inv := fun p => Prod.ext (hg t p.2 p.1) rfl
    continuous_toFun := cF.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cG.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cF,cG,?_,?_⟩
  · intro p
    change F 0 p = p
    simp [F,f]
  apply image_congr
  intro p _
  change F 1 p = _
  simp [F,f]

end Tame.PairArc
-- END ORIGINAL: MonoMotion
end
end
