module

public import SweepSpacing
public import ShapeAdjusted
public import ShapeCertificate
public import StrongChartsDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Split Model Lift
noncomputable section
set_option maxHeartbeats 2800000 in
theorem fixed_series_spaced {K : Knot} (h : ManyHits K (Option Bool))
    (no : ¬ Minor.HasCertificate K) (bad : ¬ OpenPairs K) :
    ∃ H a : ℝ, 0 < H ∧ H < 3/4 ∧ 0 < a ∧
    ∀ T : ℕ → PairLevel, Function.Injective T → (∀ n i, T n i ∈ Ioc 0 H) →
    ∀ q : ℕ → Shape, (∀ n, (q n).Safe a) → ∀ budget : ℕ → ℝ, (∀ n, 0 < budget n) →
    ∀ L : Set (Set Space), L.Countable → ∃ R : ℕ → ConeTest K, Controlled T R budget L ∧ FixedCharts T R ∧
      (∀ n i d u, (R n).E i (topEdge d,u) = (R n).E i (bottom d,u)) ∧
      (∀ n, CrossSpacing K (R n).ρ (R n).τ (R n).σ (R n).η) ∧
      ∀ n, (R n).p = (q n).p ∧ (R n).μ = (q n).μ ∧ (R n).κ = (q n).κ := by
  obtain ⟨ρ,hρ,_,τ,σ,m,hits⟩ := h
  have ht := m.tau_pos
  have hσ := m.sigma_pos
  let δ := σ/4
  have he : 0 < δ := div_pos hσ (by norm_num)
  have spare : δ + 2*δ ≤ σ := by
    apply le_trans (b := 2*δ + 2*δ) (add_le_add_left
      (le_mul_of_one_le_left he.le one_le_two) _)
    rw [← two_mul,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
    exact (mul_div_cancel₀ σ (by norm_num : (4:ℝ) ≠ 0)).le
  have pair : 2*δ ≤ σ := (le_add_of_nonneg_left he.le).trans spare
  have smallδ : δ < ρ := ((le_mul_of_one_le_left he.le one_le_two).trans pair).trans_lt
    (m.sigma_small.trans_lt (half_lt_self hρ))
  have cross := m.cross_spacing pair
  have com := (compact_box K τ).inter_right (Inputs.closed_marginSet τ K ht ρ σ)
  obtain ⟨c,hc,uniform⟩ := Inputs.remove_cutoffs τ K ht com
    (fun _ hx => Inputs.valid_marginSet τ K ht hρ hσ hx.2)
  obtain ⟨ε,hε,unit,near⟩ := uniform δ he
  obtain ⟨a,ha,ae,tol,cert⟩ := certified_shapes K ht hρ hc hε
  have htol : ∀ q : Shape, q.Safe a → 0 < tol q := fun q h => (cert q h).1
  let H := ε/2
  have hH : 0 < H := half_pos hε
  have hH' : H < 3/4 := (div_lt_div_of_pos_right unit zero_lt_two).trans (by norm_num)
  refine ⟨H,a,hH,hH',ha,?_⟩
  intro T inj inside q safe budget pos L cl
  let lo (n : ℕ) := min (T n false) (T n true)
  have hlo (n) := lt_min (inside n false).1 (inside n true).1
  have hl (n) : T n ∈ levelsIn (lo n) H := by
    intro i
    refine ⟨?_,(inside n i).2⟩
    cases i
    · exact min_le_left _ _
    exact min_le_right _ _
  choose W hw hs cap signs using fun n => capture_width K ht (hlo n) hH'
  obtain ⟨C,cc,sc,bc,sel,ctrl,compat,miss⟩ :=
    choose_all_grid_weights K ht W hw hs bad T (fun n i => (inside n i).1) L cl
  choose E ce se be sp using fun k => level_selection (σ := σ) K ht (hw k) (hs k)
    (lt_min (htol _ (safe k)) (pos k)) hc (q k).p (q k).μ (q k).κ no (cc k) (sel k)
  have be' (k) : Budget K (E k) (tol (q k)) :=
    fun i x r hr => (lt_min_iff.mp (be k i x r hr)).1
  let R (n : ℕ) : ConeTest K :=
    ⟨τ,W n,ρ,σ,c,δ,(q n).p,(q n).μ,(q n).κ,hw n,hs n,ht,hc,he,E n,ce n,C n,cc n,T n⟩
  have tests (n : ℕ) (q : Shape) (safe : q.Safe a) (E : Errors τ)
      (ce : ∀ i, Continuous (E i).uncurry) (be : Budget K E (tol q))
      (level : PairLevel) (rangeL : level ∈ levelsIn (lo n) H) :
      let D : ConeTest K := { R n with p := q.p, μ := q.μ, κ := q.κ, E := E, ce := ce, level := level }
      ∀ z ∈ D.S, D.strict z ∧ D.Real z ∧ AheadHits K z.1 z.2.1 z.2.2.1 ∧
        ε ≤ timesOf D.hw D.hs z 5 - timesOf D.hw D.hs z 4 := by
    intro D
    obtain ⟨_,le,certificate⟩ := cert q safe
    obtain ⟨hp,_,hm,mp,_⟩ := safe
    rintro ⟨x,a,b,r,s⟩ ⟨levels,gaps,apart,hr,hs',red,blue,pr,ps⟩
    have bounds (i : Bool) : ‖growth K (hw n) (hs n) x i‖ < ε := by
      rw [Real.norm_eq_abs]
      exact small_increase (levels i) (bc n i x) ((hlo n).trans_le (rangeL i).1)
        (rangeL i).2
    have ne := be false x r hr
    have nf := be true x s hs'
    let h := offset (hw n) (hs n) x false
    let j := offset (hw n) (hs n) x true
    let y : Inputs τ := (((x.1,a,b),(h,j),wz K (hw n) (hs n) x,q.κ),(r,s),
      (q.p,q.μ),E false x r,E true x s)
    have pp : ‖q.p‖ < ε := by rw [Real.norm_eq_abs,abs_of_pos hp.1]; exact hp.2.trans_le ae
    have pm : ‖q.μ‖ < ε := by
      rw [Real.norm_eq_abs,abs_of_pos hm]
      exact (le_mul_of_one_le_left hm.le one_le_two).trans_lt
        (mp.trans (hp.2.trans_le ae))
    have size : ‖((q.p,q.μ),E false x r,E true x s)‖ < ε :=
      max_lt (max_lt pp pm) (max_lt (ne.trans_le le) (nf.trans_le le))
    have hy : y ∈ box K τ ∩ Inputs.marginSet τ K ρ σ :=
      ⟨⟨mem_univ _,⟨hr,hs'⟩,by rw [Metric.mem_closedBall,dist_zero_right]; exact (size.trans unit).le⟩,
        anchor_wz K (hw n) (hs n) x,gaps,apart,pr,ps⟩
    have small : ‖Inputs.controls τ K y‖ < ε := max_lt (max_lt (bounds false) (bounds true)) size
    obtain ⟨⟨ha,sep,clear,strict⟩,jb,hit⟩ := near y hy ⟨red,blue⟩ small
    obtain ⟨cr,cb⟩ := lt_min_iff.mp clear
    have counted (i : Bool) : dist (Inputs.contact τ K i y)
        (secant K x.1 (Inputs.radius τ i y)) ≤ δ := by
      rw [← hit i]
      exact (strict i).le
    have forwardPair : AheadHits K x a b :=
      ⟨ahead_of_counted K ht smallδ hr.1 pr (counted false),
        ahead_of_counted K ht smallδ hs'.1 ps (counted true)⟩
    refine ⟨⟨strict false,strict true⟩,⟨gaps,hr,hs',cr,cb,?_⟩,forwardPair,?_⟩
    · exact fit_of_samples (h := h) (j := j) (κ := q.κ) hσ gaps
        (offset_pos (hw n) (hs n) x false) (offset_pos (hw n) (hs n) x true) ha
        ((lt_add_of_pos_right _ hε).trans jb) sep (hit false) (hit true)
        (certificate x.1 h r s hr hs' pr ps _ _ ne nf)
    change ε ≤ x.1.1.val + b.val - (x.1.1.val + x.1.2.val + j.val)
    rw [add_assoc,add_sub_add_left_eq_sub]
    exact (lt_sub_iff_add_lt'.mpr jb).le
  have sol (n : ℕ) := tests n (q n) (safe n) (E n) (ce n) (be' n) (T n) (hl n)
  have marked (n : ℕ) : Marked (R n) := by
    have selected : ∀ z ∈ (R n).S, Selected K (hw n) (hs n) z.1 :=
      fun z hz => sel n z.1 hz.1
    refine ⟨⟨fun z hz => (sol n z hz).2.1,fun z hz => (sol n z hz).1,
      fun z hz => sp n z.1 hz.1 _ _ _ _ (sol n z hz).2.1 (sol n z hz).2.2.1,
      fun z hz => (selected z hz).1⟩,?_,bc n⟩
    intro z hz col
    have co := (grid_cases no (sol n z hz).2.1 (sol n z hz).2.2.1).2 col
    exact (ctrl n n false z.1 (hz.1 false)).2 co
  have charts : FixedCharts T R := by
    intro s ne
    obtain ⟨k,f,bf,levels,into⟩ :=
      shape_patch (σ := σ) (ρ := ρ) ht hc he tol htol q safe T inj lo W hw hs cap hl
        C cc bc compat E ce se be' s ne
    refine ⟨R k,f,lo k,H,fun _ => rfl,levels,into,?_,ctrl k,?_⟩
    · intro l hl z hz
      obtain ⟨_,fit,ah,_⟩ := tests k _ (bf l).1 (f.E l) (f.ce l) (bf l).2 l hl z hz
      exact grid_cases no fit ah
    intro G cg bound
    apply (R k).adjusted_moves m hits spare (sc k) f G cg
    intro p i u
    have face := signs k p i _ (bc k i p)
    exact ⟨fun e => (face.1 e).trans_le (bound u i).1,
      fun e => (bound u i).2.trans_lt (face.2 e)⟩
  obtain ⟨hp,_,hm,_,hk,hk'⟩ := safe 0
  refine ⟨R,⟨⟨marked,fun _ => rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,
    m.tau_small,hσ,hρ,hp.1,hm,hk.1,hk'⟩,fun n i x r hr => (lt_min_iff.mp (be n i x r hr)).2,
    ?_,le_rfl,⟨ε,hε,fun n z => (sol n z.val z.property).2.2.2⟩⟩,charts,se,(fun _ => cross),fun _ => ⟨rfl,rfl,rfl⟩⟩
  exact fun n => miss n true

end
end Tame.Ray.Box

end
