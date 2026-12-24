module

public import Tame.KnotRay
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray
open Set Metric Filter Topology
noncomputable section

variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ} {R : Base τ → ℝ → Space}

def lastStation := diam (range K.curve) + 2

def Tube (ρ : ℝ) := {x : Space | ∃ y ∈ range K.curve, dist x y < 2 * ρ}

def outside (R : Base τ → ℝ → Space) (z : Base τ) (r : ℝ) :=
  let u := min r (lastStation K)
  secant K z r + (R z u - secant K z u)

def inside (R : Base τ → ℝ → Space) (f : Base τ → ℝ) (z : Base τ) (s : Time) :=
  let r := s.val * f z
  secant K z r + s.val • (R z r - secant K z r)

theorem outside_eq (z : Base τ) {r : ℝ} (hr : r ≤ lastStation K) :
    outside K R z r = R z r := by
  simp only [outside,min_eq_left hr]
  abel

theorem outside_close (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K),
    dist (R z t) (secant K z t) ≤ σ) (z : Base τ) {r : ℝ} (hr : 0 ≤ r) :
    dist (outside K R z r) (secant K z r) ≤ σ := by
  let u := min r (lastStation K)
  have hM : 0 ≤ lastStation K := add_nonneg diam_nonneg (by norm_num)
  have h := hclose z u ⟨le_min hr hM, min_le_right _ _⟩
  simpa only [outside, u, dist_eq_norm, add_sub_cancel_left] using h

theorem outside_bound (m : Margins K ρ τ σ)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (z : Base τ) {r : ℝ} (hr : 0 ≤ r) {y : Space} (hy : y ∈ range K.curve) :
    r ≤ σ + dist (outside K R z r) y + diam (range K.curve) := by
  have h := dist_triangle (secant K z r) (outside K R z r) (secant K z 0)
  rw [(secant_isometry K m.tau_pos z).dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hr,
    dist_comm (secant K z r) (outside K R z r)] at h
  have hh := dist_triangle (outside K R z r) y (secant K z 0)
  have hk := dist_le_diam_of_mem (knot_compact K).isBounded hy (secant_mem K z)
  linarith [outside_close K hclose z hr]

theorem outside_avoids (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    {z : Base τ}
    (hu : z ∉ marked K (red τ) R f ∪ marked K (blue τ) R f)
    {r : ℝ} (hr : f z ≤ r) : outside K R z r ∉ range K.curve := by
  intro hit
  rcases le_or_gt r (lastStation K) with le|gt
  · rw [outside_eq K z le] at hit
    obtain ⟨a,ha⟩ := travel_surj K z _ hit
    have pos := (hf.bounds z).1.le.trans hr
    have trim := m.trim z a r pos (hf.counted z r hr) (ha ▸ hclose z r ⟨pos,le⟩)
    apply hu
    rcases le_total a.val z.2.val with h|h
    · exact Or.inl ((marked_iff K).mpr ⟨r,⟨hr,le⟩,a,trim.1 h,ha⟩)
    · exact Or.inr ((marked_iff K).mpr ⟨r,⟨hr,le⟩,a,trim.2 h,ha⟩)
  · have h := outside_bound K m hclose z ((hf.bounds z).1.le.trans hr) hit
    rw [dist_self] at h
    unfold lastStation at gt
    linarith [m.sigma_small]

theorem inside_mem (m : Margins K ρ τ σ) (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    (z : Base τ) (s : Time) : inside K R f z s ∈ Tube K ρ := by
  let r := s.val * f z
  have hr : r ∈ Icc 0 (f z) :=
    ⟨mul_nonneg s.property.1 (hf.bounds z).1.le,
      mul_le_of_le_one_left (hf.bounds z).1.le s.property.2⟩
  apply hf.tube z r hr
  have h := hclose z r ⟨hr.1,hr.2.trans (hf.bounds z).2.le⟩
  change dist (secant K z r + s.val • (R z r - secant K z r)) (secant K z r) ≤ _
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg s.property.1,← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg s.property.2).trans (h.trans m.sigma_small)

theorem inside_zero (z : Base τ) : inside K R f z 0 = second K z := by simp [inside]

theorem inside_one (z : Base τ) : inside K R f z 1 = R z (f z) := by
  simp [inside]

structure Lifted {X : Type*} [TopologicalSpace X] (R : Base τ → ℝ → Space)
    (f : Base τ → ℝ) (z : X → Base τ) : Prop where
  cS : Continuous (fun p : X × ℝ => secant K (z p.1) p.2)
  cR : Continuous (fun p : X × ℝ => R (z p.1) p.2)
  cf : Continuous (fun x => f (z x))

variable {X : Type*} [TopologicalSpace X] {z : X → Base τ}

open scoped OnePoint

def escape (R : Base τ → ℝ → Space) (f : Base τ → ℝ)
    (z : Base τ) (s : Time) : OnePoint Space :=
  if s.val = 1 then ∞ else ↑(outside K R z (f z + s.val / (1-s.val)))

theorem escape_zero (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (z : Base τ) : escape K R f z 0 = ↑(R z (f z)) := by
  simpa [escape] using congrArg OnePoint.some (outside_eq K (R := R) z (hf.bounds z).2.le)

theorem escape_one (z : Base τ) : escape K R f z 1 = ∞ := by simp [escape]

theorem escape_avoids (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (hclose : ∀ z, ∀ t ∈ Icc 0 (lastStation K), dist (R z t) (secant K z t) ≤ σ)
    {z : Base τ}
    (hu : z ∉ marked K (red τ) R f ∪ marked K (blue τ) R f)
    (s : Time) : escape K R f z s ∉ OnePoint.some '' range K.curve := by
  unfold escape
  split
  · exact OnePoint.infty_notMem_image_coe
  · have hr : f z ≤ f z + s.val / (1 - s.val) :=
      le_add_of_nonneg_right (div_nonneg s.property.1 (sub_nonneg.mpr s.property.2))
    rintro ⟨x,hx,he⟩
    exact outside_avoids K m hs hf hclose hu hr (OnePoint.coe_injective he ▸ hx)

def wrap (a : ℝ) : Time := ⟨Int.fract a,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem wrap_add (a : ℝ) (n : ℤ) : wrap (a + n) = wrap a :=
  Subtype.ext (Int.fract_add_intCast a n)

theorem continuous_wrap {Y : Type*} [TopologicalSpace Y] {a : X → ℝ}
    {g : X × Time → Y} (ha : Continuous a) (hg : Continuous g)
    (he : ∀ x, g (x,0) = g (x,1)) :
    Continuous fun x => g (x,wrap (a x)) := by
  let P := projIcc (0 : ℝ) 1 zero_le_one
  have hp (u : Time) : P u.val = u := projIcc_of_mem _ u.property
  have h : Continuous (fun q : X × ℝ => g (q.1,P q.2)) :=
    hg.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have H : Continuous (fun x => g (x,P (Int.fract (a x)))) := by
    apply ContinuousOn.comp_fract (f := fun x r => g (x,P r)) h.continuousOn ha
    intro x
    rw [show P 0 = 0 from hp 0,show P 1 = 1 from hp 1,he]
  exact H.congr (fun x => congrArg (fun y => g (x,y)) (hp (wrap (a x))))

def loopBase (a : X → ℝ) (d : X → Icc τ (1-τ)) (x : X) : Base τ :=
  (wrap (a x),d x)

theorem loop_lifted (ht : 0 < τ) (cR : Continuous R.uncurry)
    (eR : ∀ d, R (topEdge d) = R (bottom d))
    (cf : Continuous f) (ef : ∀ d, f (topEdge d) = f (bottom d))
    {a : X → ℝ} {d : X → Icc τ (1-τ)} (ha : Continuous a) (hd : Continuous d) :
    Lifted K R f (loopBase a d) := by
  have aux (S : Base τ → ℝ → Space) (c : Continuous S.uncurry)
      (e : ∀ d, S (topEdge d) = S (bottom d)) :
      Continuous fun p : X × ℝ => S (loopBase a d p.1) p.2 := by
    apply continuous_wrap (g := fun q : (X × ℝ) × Time => S (q.2,d q.1.1) q.1.2)
      (ha.comp continuous_fst)
    · exact c.comp ((continuous_snd.prodMk (hd.comp continuous_fst.fst)).prodMk continuous_fst.snd)
    · exact fun p => congrFun (e (d p.1)).symm p.2
  refine ⟨aux _ (secant_continuous K ht) (secant_periodic K),aux _ cR eR,?_⟩
  apply continuous_wrap (g := fun q : X × Time => f (q.2,d q.1)) ha
  · exact cf.comp (continuous_snd.prodMk (hd.comp continuous_fst))
  · exact fun x => (ef (d x)).symm

end
end Tame.Ray

end
