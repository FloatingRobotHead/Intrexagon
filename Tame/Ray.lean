module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Intrexagon.Balance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section
open Set Filter Metric

namespace Tame.Ray

variable {X Z : Type*} [MetricSpace X]

def primitive (d : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, d s

theorem primitive_sub {d : ℝ → ℝ} (hd : Continuous d) (a b : ℝ) :
    primitive d b - primitive d a = ∫ s in a..b, d s :=
  sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals
      (hd.intervalIntegrable 0 a) (hd.intervalIntegrable a b)).symm

theorem primitive_mono {d : ℝ → ℝ} (hd : Continuous d) (hn : ∀ s, 0 ≤ d s) :
    Monotone (primitive d) := by
  intro a b hab
  rw [← sub_nonneg, primitive_sub hd]
  exact intervalIntegral.integral_nonneg_of_forall hab hn

theorem primitive_eq_iff {d : ℝ → ℝ} (hd : Continuous d) (hn : ∀ s, 0 ≤ d s)
    {a b : ℝ} (hab : a < b) :
    primitive d a = primitive d b ↔ ∀ s ∈ Icc a b, d s = 0 := by
  have diff := primitive_sub hd a b
  constructor
  · intro he s hs
    by_contra hs'
    have hp := (hn s).lt_of_ne (Ne.symm hs')
    have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (f := fun _ => (0 : ℝ)) continuousOn_const hd.continuousOn
      (fun t _ => hn t) ⟨s, hs, hp⟩
    rw [intervalIntegral.integral_zero,← diff,he,sub_self] at hi
    exact (lt_irrefl _ hi)
  · intro h
    have hi : (∫ t in a..b, d t) = ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le hab.le]
        exact h)
    rw [intervalIntegral.integral_zero,← diff] at hi
    exact (sub_eq_zero.mp hi).symm

private theorem integral_linear (b : ℝ) : (∫ s in (0 : ℝ)..b, s) = b ^ 2 / 2 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := b) (fun x : ℝ => x) b
  rw [sub_self,sub_zero,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by
    rw [mul_two,sq]
    exact (sub_eq_iff_eq_add.mp h).symm)

def progress (K : Set X) (S : Z → ℝ → X) (z : Z) (t : ℝ) : ℝ :=
  primitive (fun s => infDist (S z s) K) t

variable {K : Set X} {S : Z → ℝ → X} {z : Z}

@[simp] theorem progress_zero : progress K S z 0 = 0 := by
  simp [progress, primitive]

theorem continuous_progress [TopologicalSpace Z] (hS : Continuous S.uncurry) :
    Continuous (progress K S).uncurry :=
  intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun z s => infDist (S z s) K) ((continuous_infDist_pt K).comp hS)

theorem progress_mono (hs : Isometry (S z)) :
    Monotone (progress K S z) :=
  primitive_mono ((continuous_infDist_pt K).comp hs.continuous)
    (fun _ => infDist_nonneg)

theorem progress_upper (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {t : ℝ} (ht : 0 ≤ t) : progress K S z t ≤ t ^ 2 / 2 := by
  have hd := (continuous_infDist_pt K).comp hs.continuous
  calc
    progress K S z t ≤ (∫ r in (0 : ℝ)..t, r) := by
      apply intervalIntegral.integral_mono_on ht (hd.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _)
      intro r hr
      have hi := infDist_le_dist_of_mem (x := S z r) h0
      rw [hs.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hi
      exact hi
    _ = t ^ 2 / 2 := integral_linear t

theorem progress_lower (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {t r u : ℝ} (hr : r ∈ Icc 0 t) (hu : 0 ≤ u) (hit : u ≤ infDist (S z r) K) :
    u ^ 2 / 2 ≤ progress K S z t := by
  have hd : Continuous (fun s => infDist (S z s) K) :=
    (continuous_infDist_pt K).comp hs.continuous
  have hru : u ≤ r := by
    have hi := hit.trans (infDist_le_dist_of_mem h0)
    rwa [hs.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hi
  have hcost : (∫ s in r-u..r, s - (r-u)) = u ^ 2 / 2 := by
    have eq := intervalIntegral.integral_comp_sub_right (a := r-u) (b := r)
      (fun x : ℝ => x) (r-u)
    rw [sub_self,sub_sub_cancel,integral_linear] at eq
    exact eq
  calc
    u ^ 2 / 2 = (∫ s in r-u..r, s - (r-u)) := hcost.symm
    _ ≤ ∫ s in r-u..r, infDist (S z s) K := by
      apply intervalIntegral.integral_mono_on (sub_le_self _ hu)
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)
        (hd.intervalIntegrable _ _)
      intro s hs'
      have hl := infDist_le_infDist_add_dist (s := K) (x := S z r) (y := S z s)
      rw [hs.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs'.2)] at hl
      change s - (r - u) ≤ infDist (S z s) K
      linarith
    _ = progress K S z r - progress K S z (r-u) := (primitive_sub hd _ _).symm
    _ ≤ progress K S z r := sub_le_self _ (by
      simpa using progress_mono (K := K) hs (sub_nonneg.mpr hru))
    _ ≤ progress K S z t := progress_mono hs hr.2

theorem prefix_near (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {ρ t r : ℝ} (hp : 0 < ρ) (hr : r ∈ Icc 0 t) (cost : progress K S z t ≤ ρ ^ 2) :
    infDist (S z r) K < 3 * ρ / 2 := by
  by_contra! ge
  have low := progress_lower hs h0 hr (by positivity : 0 ≤ 3 * ρ / 2) ge
  nlinarith only [low,cost,sq_pos_of_pos hp]

theorem counted_ge (hs : Isometry (S z)) (h0 : S z 0 ∈ K)
    {t ρ : ℝ} (ht : 0 ≤ t) (hc : ρ ^ 2 / 2 ≤ progress K S z t) :
    ρ ≤ t := by
  have hh := hc.trans (progress_upper hs h0 ht)
  by_contra! h
  nlinarith

def tilted (K : Set X) (S : Z → ℝ → X) (ρ : ℝ) (z : Z) (t : ℝ) : ℝ :=
  progress K S z t + ρ ^ 2 * t / (2 * (diam K + 2))

theorem tilted_strictMono (hs : Isometry (S z)) {ρ : ℝ} (hp : 0 < ρ) :
    StrictMono (tilted K S ρ z) := by
  have hden : 0 < 2 * (diam K + 2) := by linarith [diam_nonneg (s := K)]
  intro s t hst
  exact add_lt_add_of_le_of_lt (progress_mono hs hst.le)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst (sq_pos_of_pos hp)) hden)

structure IsCutoff [TopologicalSpace Z] (K : Set X) (S : Z → ℝ → X) (ρ : ℝ)
    (f : Z → ℝ) : Prop where
  continuous : Continuous f
  bounds : ∀ z, f z ∈ Ioo 0 (diam K + 2)
  equation : ∀ z t, tilted K S ρ z t = ρ ^ 2 ↔ t = f z
  counted : ∀ z t, f z ≤ t → ρ ^ 2 / 2 ≤ progress K S z t
  tube : ∀ z t, t ∈ Icc 0 (f z) → ∀ x, dist x (S z t) ≤ ρ / 2 →
    ∃ y ∈ K, dist x y < 2 * ρ

theorem existsUnique_cutoff [TopologicalSpace Z] (hK : IsCompact K)
    (hS : Continuous S.uncurry) (hs : ∀ z, Isometry (S z)) (h0 : ∀ z, S z 0 ∈ K)
    {ρ : ℝ} (hp : 0 < ρ) (hsmall : ρ < 1 / 10) :
    ∃! f : Z → ℝ, IsCutoff K S ρ f := by
  have hM : 0 < diam K + 2 := by linarith [diam_nonneg (s := K)]
  have hden : 0 < 2 * (diam K + 2) := by linarith
  have hcont : Continuous (tilted K S ρ).uncurry :=
    (continuous_progress (K := K) hS).add
      ((continuous_const.mul continuous_snd).div_const _)
  have hlt (z : Z) : tilted K S ρ z 0 < ρ ^ 2 := by
    simpa [tilted] using sq_pos_of_pos hp
  have hgt (z : Z) : ρ ^ 2 < tilted K S ρ z (diam K + 2) := by
    by_contra! le
    have cost : progress K S z (diam K + 2) ≤ ρ ^ 2 :=
      (le_add_of_nonneg_right (div_pos (mul_pos (sq_pos_of_pos hp) hM) hden).le).trans le
    have near := prefix_near (hs z) (h0 z) hp ⟨hM.le,le_rfl⟩ cost
    have h := dist_le_infDist_add_diam (x := S z (diam K + 2)) hK.isBounded (h0 z)
    rw [(hs z).dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hM.le] at h
    linarith only [h,near,hsmall]
  have mono (z) := tilted_strictMono (K := K) (hs z) hp
  obtain ⟨f,cf,ef⟩ := Vertical.continuous_crossing hcont (continuous_const (y := ρ ^ 2))
    (fun z => (mono z).monotone) (fun z => ⟨_,_,(hlt z).le,(hgt z).le⟩)
    (fun z _ _ s t lt => (mono z lt).ne (s.trans t.symm))
  have bf (z) : f z ∈ Ioo 0 (diam K + 2) := by
    have e := (ef z (f z)).mpr rfl
    exact ⟨(mono z).lt_iff_lt.mp ((hlt z).trans_eq e.symm),
      (mono z).lt_iff_lt.mp (e.trans_lt (hgt z))⟩
  refine ⟨f, ⟨cf, bf, ef, ?_, ?_⟩, ?_⟩
  · intro z t ht
    apply le_trans _ (progress_mono (hs z) ht)
    have e := (ef z (f z)).mpr rfl
    unfold tilted at e
    have e' : ρ ^ 2 * f z / (2 * (diam K + 2)) ≤ ρ ^ 2 / 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_left (bf z).2.le (sq_nonneg ρ)]
    linarith
  · intro z t ht x hx
    have e := (ef z (f z)).mpr rfl
    unfold tilted at e
    have ht0 := div_pos (mul_pos (sq_pos_of_pos hp) (bf z).1) hden
    have hnear := prefix_near (hs z) (h0 z) hp ht ((le_add_of_nonneg_right ht0.le).trans_eq e)
    apply (infDist_lt_iff ⟨_, h0 z⟩).mp
    have hi := infDist_le_infDist_add_dist (x := x) (y := S z t) (s := K)
    linarith
  · intro g hg
    ext z
    exact (ef z (g z)).mp ((hg.equation z (g z)).mpr rfl)

section StraightIntervals

def lineMass (γ : ℝ → X) (L : Set X) : ℝ → ℝ :=
  primitive (fun s => infDist (γ s) L)

def lineCoordinate (γ : ℝ → X) (L : Set X) (t : ℝ) : ℝ :=
  lineMass γ L t / lineMass γ L 1

variable {γ : ℝ → X} {L : Set X}

theorem lineMass_eq_iff (hγ : Continuous γ) (hc : IsClosed L) (hne : L.Nonempty)
    {a b : ℝ} (hab : a < b) :
    lineMass γ L a = lineMass γ L b ↔ ∀ s ∈ Icc a b, γ s ∈ L := by
  rw [lineMass, primitive_eq_iff (d := fun s => infDist (γ s) L) ((continuous_infDist_pt L).comp hγ)
    (fun _ => infDist_nonneg) hab]
  simp only [hc.mem_iff_infDist_zero hne]

theorem lineMass_mono (hγ : Continuous γ) : Monotone (lineMass γ L) :=
  primitive_mono ((continuous_infDist_pt L).comp hγ) (fun _ => infDist_nonneg)

@[simp] theorem lineMass_zero : lineMass γ L 0 = 0 := by simp [lineMass, primitive]

theorem lineMass_pos (hγ : Continuous γ) (hc : IsClosed L) (hne : L.Nonempty)
    (hoff : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ L) : 0 < lineMass γ L 1 := by
  have h := lineMass_mono (L := L) hγ zero_le_one
  have hn : lineMass γ L 0 ≠ lineMass γ L 1 := by
    obtain ⟨s, hs, hnot⟩ := hoff
    exact fun he => hnot ((lineMass_eq_iff hγ hc hne zero_lt_one).mp he s hs)
  simpa using h.lt_of_ne hn

theorem lineCoordinate_properties (hγ : Continuous γ) (hc : IsClosed L) (hne : L.Nonempty)
    (hoff : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ L) :
    lineCoordinate γ L 0 = 0 ∧ lineCoordinate γ L 1 = 1 ∧
    Monotone (lineCoordinate γ L) ∧
    ∀ a b, a < b →
      (lineCoordinate γ L a = lineCoordinate γ L b ↔ ∀ s ∈ Icc a b, γ s ∈ L) := by
  have hp := lineMass_pos hγ hc hne hoff
  refine ⟨by simp [lineCoordinate], div_self hp.ne', ?_, ?_⟩
  · intro a b hab
    exact div_le_div_of_nonneg_right (lineMass_mono hγ hab) hp.le
  · intro a b hab
    exact (div_left_inj₀ hp.ne').trans (lineMass_eq_iff hγ hc hne hab)

end StraightIntervals

section Hits
variable {X Z T : Type*} [MetricSpace X] [MetricSpace T] [CompactSpace T]
variable {S : Z → ℝ → X}

variable [TopologicalSpace Z] [CompactSpace Z] {u : Z × T → X}

def hitSet (C : Set (Z × T)) (u : Z × T → X) (R : Z → ℝ → X) (f : Z → ℝ)
    (M : ℝ) : Set (Z × ℝ) :=
  {p | p.2 ∈ Icc (f p.1) M ∧ ∃ a, (p.1,a) ∈ C ∧ R p.1 p.2 = u (p.1,a)}

theorem compact_hits {C : Set (Z × T)} (hC : IsClosed C) (hu : Continuous u)
    {R : Z → ℝ → X} (hR : Continuous R.uncurry)
    {f : Z → ℝ} (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (M : ℝ) :
    IsCompact (hitSet C u R f M) := by
  have hroot : IsClosed {p : Z × ℝ | ∃ a, (p.1,a) ∈ C ∧ R p.1 p.2 = u (p.1,a)} := by
    let D := {q : (Z × ℝ) × T | (q.1.1,q.2) ∈ C ∧ R q.1.1 q.1.2 = u (q.1.1,q.2)}
    have hD : IsClosed D :=
      (hC.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
        (isClosed_eq (hR.comp continuous_fst) (hu.comp (continuous_fst.fst.prodMk continuous_snd)))
    have he : {p : Z × ℝ | ∃ a, (p.1,a) ∈ C ∧ R p.1 p.2 = u (p.1,a)} = Prod.fst '' D := by
      ext p
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨(p,a),⟨ha,h⟩,rfl⟩
      · rintro ⟨⟨p,a⟩,h,rfl⟩
        exact ⟨a,h⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace D hD
  have hbound : IsClosed {p : Z × ℝ | p.2 ∈ Icc (f p.1) M} :=
    (isClosed_le (hf.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  have hh : IsClosed (hitSet C u R f M) := hbound.inter hroot
  apply (isCompact_univ.prod (isCompact_Icc (a := 0) (b := M))).of_isClosed_subset hh
  intro p hp
  exact ⟨mem_univ _, le_trans (h0 _) hp.1.1, hp.1.2⟩

end Hits

end Tame.Ray

end
