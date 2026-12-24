module

public import Tame.Statement
public import Tame.Ray
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Tactic.Abel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section
open Set Metric
namespace Tame.Ray

variable (K : Knot)

theorem knot_fract (x : ℝ) : K.curve (Int.fract x) = K.curve x := by
  simpa only [Int.fract, mul_one] using K.periodic.sub_int_mul_eq (x := x) ⌊x⌋

section
open Filter Topology Set
variable {K : Knot} {s t : ℝ}

theorem fract_of_curve_eq (e : K.curve s = K.curve t) : Int.fract s = Int.fract t :=
  K.embedded ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ((knot_fract K s).trans (e.trans (knot_fract K t).symm))

theorem period_of_curve_eq (e : K.curve s = K.curve t) : Function.Periodic K.curve (t-s) := by
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp (fract_of_curve_eq e.symm)
  rw [hz]
  simpa only [mul_one] using K.periodic.int_mul z

theorem transfer_often {R : Space → Prop} (eq : K.curve s = K.curve t)
    (h : ∃ᶠ u in 𝓝 s, R (K.curve u)) : ∃ᶠ u in 𝓝 t, R (K.curve u) := by
  have lim : Tendsto (fun u => u + (t-s)) (𝓝 s) (𝓝 t) := by
    simpa only [id_eq, add_sub_cancel] using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 s) (𝓝 s)).add_const (t-s)
  intro never
  obtain ⟨u,hu,no⟩ := (h.and_eventually (lim.eventually never)).exists
  exact no (show R (K.curve (u + (t-s))) by rwa [period_of_curve_eq eq])

end

theorem knot_distinct {a b : ℝ} (h : a < b) (h' : b < a + 1) : K.curve a ≠ K.curve b := by
  intro e
  obtain ⟨j,hj⟩ := Int.fract_eq_fract.mp (fract_of_curve_eq e.symm)
  have p : (0 : ℝ) < j := hj ▸ sub_pos.mpr h
  have q : (j : ℝ) < 1 := hj ▸ sub_lt_iff_lt_add'.mpr h'
  exact (show (1:ℤ) ≤ j from Int.add_one_le_of_lt (by exact_mod_cast p)).not_gt (by exact_mod_cast q)

theorem knot_eq_of_close {s t : ℝ} (e : K.curve s = K.curve t)
    (st : s < t + 1) (ts : t < s + 1) : s = t := by
  exact le_antisymm (le_of_not_gt fun h => knot_distinct K h st e.symm)
    (le_of_not_gt fun h => knot_distinct K h ts e)

theorem knot_compact : IsCompact (range K.curve) := by
  rw [← K.periodic.image_Icc zero_lt_one 0]
  exact isCompact_Icc.image K.continuous

theorem turn_image {C : Set Space} (sub : C ⊆ range K.curve) (a : ℝ) :
    K.curve '' (Icc a (a+1) ∩ K.curve ⁻¹' C) = C := by
  rw [image_inter_preimage, K.periodic.image_Icc zero_lt_one, inter_eq_right.mpr sub]

theorem turn_embedding {S : Set ℝ} {a : ℝ} (cl : IsClosed S) (off : a ∉ S) :
    Topology.IsEmbedding (fun u : ↥(Icc a (a+1) ∩ S) => K.curve u) := by
  let D := Icc a (a+1) ∩ S
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.inter_right cl)
  have gap (x y : D) : x.val < y.val + 1 :=
    x.property.1.2.trans_lt (add_lt_add_left
      (y.property.1.1.lt_of_ne fun e => off (e.symm ▸ y.property.2)) _)
  exact ((K.continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun x y e => Subtype.ext (knot_eq_of_close K e (gap x y) (gap y x)))).isEmbedding

abbrev Base (τ : ℝ) := Time × Icc τ (1-τ)

variable {τ : ℝ}

def first (z : Base τ) : Space := K.curve z.1
def second (z : Base τ) : Space := K.curve (z.1.val + z.2.val)
def direction (z : Base τ) : Space :=
  ‖second K z - first K z‖⁻¹ • (second K z - first K z)

def secant (z : Base τ) (r : ℝ) : Space := second K z + r • direction K z

theorem secant_nonzero (hτ : 0 < τ) (z : Base τ) : second K z - first K z ≠ 0 :=
  sub_ne_zero.mpr (knot_distinct K
    (lt_add_of_pos_right _ (hτ.trans_le z.2.property.1))
    (add_lt_add_right (z.2.property.2.trans_lt (sub_lt_self _ hτ)) _)).symm

theorem secant_continuous (hτ : 0 < τ) : Continuous (secant K (τ := τ)).uncurry := by
  have hP : Continuous (first K (τ := τ)) := K.continuous.comp continuous_fst.subtype_val
  have hQ : Continuous (second K (τ := τ)) :=
    K.continuous.comp (continuous_fst.subtype_val.add continuous_snd.subtype_val)
  have hD : Continuous (direction K (τ := τ)) :=
    ((hQ.sub hP).norm.inv₀ fun z => norm_ne_zero_iff.mpr (secant_nonzero K hτ z)).smul
      (hQ.sub hP)
  exact (hQ.comp continuous_fst).add (continuous_snd.smul (hD.comp continuous_fst))

theorem Split.scalar_direction (K : Knot) {τ : ℝ} (ht : 0 < τ) (z : Base τ) :
    second K z - first K z = ‖second K z - first K z‖ • direction K z := by
  rw [direction,smul_inv_smul₀ (norm_ne_zero_iff.mpr (secant_nonzero K ht z))]

theorem Split.direction_norm (K : Knot) {τ : ℝ} (ht : 0 < τ) (z : Base τ) :
    ‖direction K z‖ = 1 := by
  rw [direction,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (secant_nonzero K ht z))]

theorem secant_isometry (hτ : 0 < τ) (z : Base τ) : Isometry (secant K z) := by
  have hd := Split.direction_norm K hτ z
  apply isometry_iff_dist_eq.mpr
  intro a b
  rw [dist_eq_norm, secant, secant, add_sub_add_left_eq_sub, ← sub_smul,
    norm_smul, hd, mul_one, Real.norm_eq_abs, Real.dist_eq]

@[simp] theorem secant_zero (z : Base τ) : secant K z 0 = second K z := by
  simp [secant]

theorem secant_first (hτ : 0 < τ) (z : Base τ) :
    secant K z (-‖second K z - first K z‖) = first K z := by
  rw [secant,neg_smul,← Split.scalar_direction K hτ z,← sub_eq_add_neg,sub_sub_cancel]

theorem secant_mem (z : Base τ) : secant K z 0 ∈ range K.curve := by
  rw [secant_zero]
  exact ⟨_, rfl⟩

def bottom (t : Icc τ (1 - τ)) : Base τ := (⟨0, ⟨le_rfl,zero_le_one⟩⟩,t)
def topEdge (t : Icc τ (1 - τ)) : Base τ := (⟨1, ⟨zero_le_one,le_rfl⟩⟩,t)

theorem first_periodic (t : Icc τ (1 - τ)) : first K (topEdge t) = first K (bottom t) := by
  simpa [first, topEdge, bottom] using K.periodic 0

theorem secant_periodic (t : Icc τ (1 - τ)) :
    secant K (topEdge t) = secant K (bottom t) := by
  have hQ : second K (topEdge t) = second K (bottom t) := by
    simpa [second, topEdge, bottom, add_comm] using K.periodic (t : ℝ)
  funext r
  rw [secant, secant, direction, direction, first_periodic, hQ]

theorem knot_cutoff (hτ : 0 < τ) {ρ : ℝ} (hp : 0 < ρ) (hsmall : ρ < 1/10) :
    ∃ f : Base τ → ℝ,
      IsCutoff (range K.curve) (secant K) ρ f ∧
      (∀ t, f (topEdge t) = f (bottom t)) := by
  obtain ⟨f,hf,_⟩ := existsUnique_cutoff (knot_compact K) (secant_continuous K hτ)
    (secant_isometry K hτ) (secant_mem K) hp hsmall
  refine ⟨f,hf,fun t => (hf.equation (bottom t) _).mp ?_⟩
  have h := (hf.equation (topEdge t) _).mpr rfl
  unfold tilted progress at h ⊢
  rw [secant_periodic K t] at h
  exact h

def travel (p : Base τ × Time) : Space := K.curve (p.1.1.val + p.2.val)

theorem travel_continuous : Continuous (travel K (τ := τ)) :=
  K.continuous.comp (continuous_fst.fst.subtype_val.add continuous_snd.subtype_val)

def red (τ : ℝ) : Set (Base τ × Time) :=
  {p | 2*τ ≤ p.2.val ∧ p.2.val + 2*τ ≤ p.1.2.val}

def blue (τ : ℝ) : Set (Base τ × Time) :=
  {p | p.1.2.val + 2*τ ≤ p.2.val ∧ p.2.val + 2*τ ≤ 1}

theorem red_closed : IsClosed (red τ) :=
  (isClosed_le continuous_const continuous_snd.subtype_val).inter
    (isClosed_le (continuous_snd.subtype_val.add continuous_const) continuous_fst.snd.subtype_val)

theorem blue_closed : IsClosed (blue τ) :=
  (isClosed_le (continuous_fst.snd.subtype_val.add continuous_const)
    continuous_snd.subtype_val).inter
      (isClosed_le (continuous_snd.subtype_val.add continuous_const) continuous_const)

theorem splice_shift {K : Knot} {x y : ℝ} (e : K.curve x = K.curve y) (r : ℝ) :
    K.curve (x+r) = K.curve (y+r) := by
  simpa only [add_right_comm x r,add_sub_cancel] using (period_of_curve_eq e (x+r)).symm

def fieldKey (z : Base τ) (x : Space) := (first K z,z.2.val,x)

theorem colors_distinct (hτ : 0 < τ) (z : Base τ) (a b : Time)
    (ha : (z,a) ∈ red τ) (hb : (z,b) ∈ blue τ) :
    travel K (z,a) ≠ travel K (z,b) := by
  have pos := mul_pos (two_pos : (0:ℝ) < 2) hτ
  have lt : a.val < b.val := ((lt_add_of_pos_right _ pos).trans_le ha.2).trans
    ((lt_add_of_pos_right _ pos).trans_le hb.1)
  have bl : b.val < 1 := (lt_add_of_pos_right _ pos).trans_le hb.2
  exact knot_distinct K (add_lt_add_right lt _)
    ((add_lt_add_right bl _).trans_le (add_le_add_left (le_add_of_nonneg_right a.property.1) _))

def Gaps (z : Base τ) (a b : Time) (σ : ℝ) : Prop :=
  σ ≤ a.val ∧ σ ≤ z.2.val - a.val ∧ σ ≤ b.val - z.2.val ∧ σ ≤ 1 - b.val

structure Margins (ρ τ σ : ℝ) : Prop where
  tau_pos : 0 < τ
  tau_small : τ < 1/4
  sigma_pos : 0 < σ
  sigma_small : σ ≤ ρ/2
  trim : ∀ (z : Base τ) (a : Time) (r : ℝ),
    0 ≤ r → ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z r →
    dist (travel K (z,a)) (secant K z r) ≤ σ →
    (a.val ≤ z.2.val → (z,a) ∈ red τ) ∧
    (z.2.val ≤ a.val → (z,a) ∈ blue τ)
  small : σ ≤ 2*τ
  selector : ∃ F : Space × ℝ × Space → ℝ, Continuous F ∧
    (∀ y, F y ∈ Icc (0 : ℝ) 1) ∧
    ∀ (z : Base τ) (a b : Time), (z,a) ∈ red τ → (z,b) ∈ blue τ →
    ∀ x : Space, (dist x (travel K (z,a)) ≤ 2*σ → F (fieldKey K z x) = 0) ∧
      (dist x (travel K (z,b)) ≤ 2*σ → F (fieldKey K z x) = 1)

theorem Margins.separate {K : Knot} {ρ τ σ : ℝ} (m : Margins K ρ τ σ)
    (z : Base τ) (a b : Time) (r s : ℝ) (ha : (z,a) ∈ red τ) (hb : (z,b) ∈ blue τ)
    (hra : dist (travel K (z,a)) (secant K z r) ≤ σ)
    (hsb : dist (travel K (z,b)) (secant K z s) ≤ σ) :
    Gaps z a b σ ∧ σ ≤ |r-s| := by
  refine ⟨⟨m.small.trans ha.1,m.small.trans (le_sub_iff_add_le'.mpr ha.2),
    m.small.trans (le_sub_iff_add_le'.mpr hb.1),m.small.trans (le_sub_iff_add_le'.mpr hb.2)⟩,?_⟩
  by_contra! lt
  obtain ⟨F,_,_,pick⟩ := m.selector
  obtain ⟨red0,blue1⟩ := pick z a b ha hb (secant K z r)
  rw [dist_comm] at hra hsb
  have tri := dist_triangle (secant K z r) (secant K z s) (travel K (z,b))
  rw [(secant_isometry K m.tau_pos z).dist_eq, Real.dist_eq] at tri
  rw [two_mul] at red0 blue1
  exact zero_ne_one ((red0 (hra.trans (le_add_of_nonneg_right m.sigma_pos.le))).symm.trans
    (blue1 (tri.trans (add_le_add lt.le hsb))))

theorem knot_margins {ρ : ℝ} (hp : 0 < ρ) : ∃ τ σ, Margins K ρ τ σ := by
  have c : Continuous (fun p : Time × Time => K.curve (p.1.val + p.2.val)) :=
    K.continuous.comp (continuous_fst.subtype_val.add continuous_snd.subtype_val)
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c) (ρ/2) (half_pos hp)
  let τ := min (δ/3) (1/8)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ' : τ < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let g (p : Base τ × Time) := fieldKey K p.1 (travel K p)
  have cg : Continuous g :=
    (K.continuous.comp continuous_fst.fst.subtype_val).prodMk
      (continuous_fst.snd.subtype_val.prodMk (travel_continuous K))
  have dis : Disjoint (g '' red τ) (g '' blue τ) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨z,a⟩,ha,rfl⟩ ⟨⟨w,b⟩,hb,e⟩
    change (first K w,w.2.val,travel K (w,b)) = (first K z,z.2.val,travel K (z,a)) at e
    obtain ⟨eq,ee⟩ := Prod.mk.inj e
    obtain ⟨gap,et⟩ := Prod.mk.inj ee
    exact colors_distinct K hτ z a b ha
      ⟨by change z.2.val + 2*τ ≤ b.val; rw [← gap]; exact hb.1,hb.2⟩
      (et.symm.trans (splice_shift eq b.val))
  obtain ⟨η,hη,sep⟩ := dis.exists_cthickenings (red_closed.isCompact.image cg)
    (blue_closed.isCompact.image cg).isClosed
  let σ := min (2*τ) (min (ρ/2) (η/2))
  have hσ : 0 < σ := lt_min (by positivity) (lt_min (half_pos hp) (half_pos hη))
  have hσρ : σ ≤ ρ/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  refine ⟨τ,σ,hτ,hτ',hσ,hσρ,?_,min_le_left _ _,?_⟩
  · intro z a r hr hc hd
    have hiso := secant_isometry K hτ z
    have hg := counted_ge hiso (secant_mem K z) hr hc
    have away (u : Time) (s : ℝ) (hs : s ≤ 0)
        (he : secant K z s = K.curve (z.1.val + u.val)) : 2*τ < |a.val - u.val| := by
      by_contra! h
      have near : dist (z.1,a) (z.1,u) < δ := by
        rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Subtype.dist_eq,Real.dist_eq]
        linarith only [h,hδ,show τ ≤ δ/3 from min_le_left _ _]
      have hnear := hcont near
      change dist (travel K (z,a)) (K.curve (z.1.val + u.val)) < ρ/2 at hnear
      rw [← he] at hnear
      have far : ρ ≤ r - s := le_sub_iff_add_le.mpr ((add_le_of_nonpos_right hs).trans hg)
      have tri := dist_triangle (secant K z r) (travel K (z,a)) (secant K z s)
      rw [hiso.dist_eq,Real.dist_eq,abs_of_pos (hp.trans_le far),dist_comm (secant K z r)] at tri
      exact far.not_gt (tri.trans_lt ((add_lt_add_of_le_of_lt (hd.trans hσρ) hnear).trans_eq
        (add_halves ρ)))
    have hfirst := secant_first K hτ z
    have hp0 : 2*τ < |a.val-0| := away 0 _ (neg_nonpos.mpr (norm_nonneg _))
      (by change _ = K.curve (z.1.val+0); rw [add_zero]; exact hfirst)
    have hp1 : 2*τ < |a.val-1| := away 1 _ (neg_nonpos.mpr (norm_nonneg _))
      (by change _ = K.curve (z.1.val+1); rw [K.periodic]; exact hfirst)
    have hp2 : 2*τ < |a.val-z.2.val| := away
      ⟨z.2.val,hτ.le.trans z.2.property.1,z.2.property.2.trans (sub_le_self _ hτ.le)⟩ 0
      le_rfl (secant_zero K z)
    rw [sub_zero, abs_of_nonneg a.property.1] at hp0
    rw [abs_of_nonpos (sub_nonpos.mpr a.property.2),neg_sub] at hp1
    constructor
    · intro ha
      rw [abs_of_nonpos (sub_nonpos.mpr ha),neg_sub] at hp2
      exact ⟨hp0.le,le_sub_iff_add_le'.mp hp2.le⟩
    · intro ha
      rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hp2
      exact ⟨le_sub_iff_add_le'.mp hp2.le,le_sub_iff_add_le'.mp hp1.le⟩
  · obtain ⟨F,g0,g1,hF⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_cthickening isClosed_cthickening sep
    refine ⟨F,F.continuous,hF,?_⟩
    intro z a b ha hb x
    have near (y : Space) (le : dist x y ≤ 2*σ) :
        dist (fieldKey K z x) (fieldKey K z y) ≤ η := by
      simp only [fieldKey,Prod.dist_eq,dist_self,max_le_iff]
      have hση : σ ≤ η/2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨hη.le,hη.le,by linarith only [le,hση]⟩
    exact ⟨fun le => g0 (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem g ha) (near _ le)),
      fun le => g1 (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem g hb) (near _ le))⟩

def marked (C : Set (Base τ × Time)) (R : Base τ → ℝ → Space) (f : Base τ → ℝ) :
    Set (Base τ) :=
  Prod.fst '' hitSet C (travel K) R f (diam (range K.curve) + 2)

theorem marked_iff {C : Set (Base τ × Time)} {R : Base τ → ℝ → Space} {f : Base τ → ℝ}
    {z : Base τ} :
    z ∈ marked K C R f ↔
      ∃ t ∈ Icc (f z) (diam (range K.curve) + 2), ∃ a, (z,a) ∈ C ∧ R z t = travel K (z,a) := by
  constructor
  · rintro ⟨⟨z,t⟩,⟨ht,h⟩,rfl⟩
    exact ⟨t,ht,h⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨(z,t),⟨ht,h⟩,rfl⟩

theorem travel_surj (z : Base τ) (x : Space) (hx : x ∈ range K.curve) :
    ∃ a, x = travel K (z,a) := by
  rw [← K.periodic.image_Icc zero_lt_one z.1.val] at hx
  obtain ⟨t,⟨l,u⟩,rfl⟩ := hx
  refine ⟨⟨t-z.1.val,sub_nonneg.mpr l,sub_le_iff_le_add'.mpr u⟩,?_⟩
  change K.curve t = K.curve (z.1.val + (t-z.1.val))
  rw [add_sub_cancel]

end Tame.Ray

end
