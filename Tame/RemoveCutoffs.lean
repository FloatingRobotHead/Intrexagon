module

public import Tame.UniformChange
public import Tame.LongSeparate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split.Inputs
open Tame.Model Tame.Lift Set Filter Topology
noncomputable section
variable (τ : ℝ) (K : Knot)

def k (i : Bool) (x : Inputs τ) : ℝ := if i then (κ τ x).val else 1 - (κ τ x).val
def m (i : Bool) : ℝ := if i then -1 else 1
def radius (i : Bool) (x : Inputs τ) : ℝ := if i then s τ x else r τ x
def err (i : Bool) (x : Inputs τ) : Point := if i then f τ x else e τ x
def contact (i : Bool) (x : Inputs τ) : Space := travel K (z τ x,if i then b τ x else a τ x)

def target (δ : ℝ) (i : Bool) (x : Inputs τ) :=
  sample δ (A τ K x) (U τ K x) (W τ K x) (Z τ K x) (k τ i x) (m i) (radius τ i x)
    (p τ x) (μ τ x) (err τ i x)

def changedHit (δ σ : ℝ) (i : Bool) (x : Inputs τ) :=
  change δ σ (A τ K x) (U τ K x) (W τ K x) (Z τ K x) (dir τ K x) (k τ i x) (m i)
    (radius τ i x) (p τ x) (μ τ x) (err τ i x)

theorem ck (i : Bool) : Continuous (k τ i) := by
  cases i
  · exact continuous_const.sub (cκ τ).subtype_val
  · exact (cκ τ).subtype_val
theorem cRadius (i : Bool) : Continuous (radius τ i) := by cases i; exact (cr τ); exact (cs τ)
theorem cErr (i : Bool) : Continuous (err τ i) := by cases i; exact (ce τ); exact (cf τ)
theorem cContact (i : Bool) : Continuous (contact τ K i) := by
  cases i
  · exact (travel_continuous K).comp ((cz τ).prodMk (ca τ))
  · exact (travel_continuous K).comp ((cz τ).prodMk (cb τ))

variable {δ σ : ℝ}

theorem cTarget (hd : 0 < δ) (i : Bool) : Continuous (target τ K δ i) :=
  sample_cont hd (cA τ K) (cU τ K) (cW τ K) (cZ τ K) (ck τ i) continuous_const
    (cRadius τ i) (cp τ) (cμ τ) (cErr τ i)

theorem cChangedHit (ht : 0 < τ) (hd : 0 < δ) (σ : ℝ) (i : Bool) :
    Continuous (changedHit τ K δ σ i) :=
  change_cont hd σ (cA τ K) (cU τ K) (cW τ K) (cZ τ K) (cdir τ K ht) (ck τ i)
    continuous_const (cRadius τ i) (cp τ) (cμ τ) (cErr τ i)

def records (δ σ : ℝ) : Set (Inputs τ) :=
  {x | changedHit τ K δ σ false x = contact τ K false x ∧
    changedHit τ K δ σ true x = contact τ K true x}

theorem closed_records (ht : 0 < τ) (hd : 0 < δ) (σ : ℝ) : IsClosed (records τ K δ σ) :=
  (isClosed_eq (cChangedHit τ K ht hd σ false) (cContact τ K false)).inter
    (isClosed_eq (cChangedHit τ K ht hd σ true) (cContact τ K true))

def points (x : Inputs τ) : Fin 6 → Space :=
  K.curve ∘ six (z τ x) (a τ x) (b τ x) (h τ x) (j τ x)

theorem cPoints : Continuous (points τ K) := by
  apply continuous_pi
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨cA τ K,cU τ K,cContact τ K false,cW τ K,cZ τ K,cContact τ K true⟩

def ok (δ σ : ℝ) : Set (Inputs τ) := {x | (h τ x).val < (a τ x).val ∧
  SeparatedTriples K (points τ K x) ∧ 2*δ < clearance τ K x ∧
  ∀ i, dist (target τ K δ i x) (secant K (z τ x) (radius τ i x)) < σ}

theorem open_ok (ht : 0 < τ) (hd : 0 < δ) (σ : ℝ) : IsOpen (ok τ K δ σ) := by
  have last : IsOpen {x | ∀ i, dist (target τ K δ i x) (secant K (z τ x) (radius τ i x)) < σ} := by
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    have hd' := (cTarget τ K hd i).dist ((secant_continuous K ht).comp ((cz τ).prodMk (cRadius τ i)))
    simpa only [Function.comp_def, Function.uncurry] using!
      (isOpen_lt hd' (continuous_const (y := σ)))
  exact (isOpen_lt (ch τ).subtype_val (ca τ).subtype_val).inter
    (((isOpen_separatedTriples K).preimage (cPoints τ K)).inter
    ((isOpen_lt continuous_const (cclearance τ K ht)).inter last))

theorem clearance_le (x : Inputs τ) (i : Bool) :
    clearance τ K x ≤ ahead (A τ K x) (U τ K x) (W τ K x) (dir τ K x) (k τ i x) := by
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem target_eq (hd : 0 < δ) (hs : 0 < σ)
    {x : Inputs τ} (hits : x ∈ records τ K δ σ) (good : x ∈ ok τ K δ σ)
    (i : Bool) : target τ K δ i x = contact τ K i x := by
  have eq : changedHit τ K δ σ i x = target τ K δ i x :=
    exact_change hd hs (good.2.2.1.le.trans (clearance_le τ K x i)) (good.2.2.2 i).le
  rw [← eq]
  cases i
  · exact hits.1
  · exact hits.2

def controls (x : Inputs τ) := ((g τ K x,t τ K x), (p τ x,μ τ x), e τ x,f τ x)

theorem cControls : Continuous (controls τ K) :=
  ((cg τ K).prodMk (ct τ K)).prodMk (((cp τ).prodMk (cμ τ)).prodMk ((ce τ).prodMk (cf τ)))

theorem zero_ok (ht : 0 < τ) (hd : 0 < δ) (hs : 0 < σ) {x : Inputs τ} (val : Valid τ K x)
    (safe : x ∈ exactSet τ K → 2*δ < clearance τ K x)
    (hits : x ∈ records τ K δ σ) (zero : controls τ K x = 0) :
    x ∈ ok τ K δ σ ∧ (z τ x).2.val + (j τ x).val < (b τ x).val := by
  simp only [controls,Prod.mk_eq_zero] at zero
  obtain ⟨⟨g,t⟩,⟨p,μ⟩,e,f⟩ := zero
  have err0 (i) : err τ i x = 0 := by cases i; exact e; exact f
  have par (i) := parallel ht (z τ x) (h := h τ x) val.1 g (k τ i x)
  have unit := direction_norm K ht (z τ x)
  have back (i) : changedHit τ K δ σ i x = secant K (z τ x) (radius τ i x) := by
    rw [changedHit,p,μ,err0]
    exact change_zero hd _ _ _ unit (par i)
  have hit (i) : secant K (z τ x) (radius τ i x) = contact τ K i x := by
    rw [← back]
    cases i
    · exact hits.1
    · exact hits.2
  have ex : x ∈ exactSet τ K := ⟨g,t,hit false,hit true⟩
  obtain ⟨a,b⟩ := (val.2 ex).split_order g t
  refine ⟨⟨a,(val.2 ex).long_separate (h := h τ x) (j := j τ x) val.1 g t,
    safe ex,fun i => ?_⟩,b⟩
  have ha := (safe ex).trans_le (clearance_le τ K x i)
  have eq : target τ K δ i x = secant K (z τ x) (radius τ i x) := by
    rw [target,p,μ,err0]
    exact parallel_sample _ _ unit (par i) hd ((show δ ≤ 2 * δ by linarith).trans ha.le)
  rw [eq,dist_self]
  exact hs

theorem remove_cutoffs (ht : 0 < τ) {E : Set (Inputs τ)} (com : IsCompact E)
    (valid : ∀ x ∈ E, Valid τ K x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ x ∈ E, x ∈ records τ K δ σ → ‖controls τ K x‖ < ε →
        x ∈ ok τ K δ σ ∧ (z τ x).2.val + (j τ x).val + ε < (b τ x).val ∧
        ∀ i, target τ K δ i x = contact τ K i x := by
  obtain ⟨δ,hd,guard⟩ := uniform_clearance τ K ht com valid
  refine ⟨δ,hd,fun σ hs => ?_⟩
  have near : ∀ᶠ e : ℝ in 𝓝 0, ∀ x ∈ E ∩ records τ K δ σ, ‖controls τ K x‖ < e →
      x ∈ ok τ K δ σ ∧ (z τ x).2.val + (j τ x).val + e < (b τ x).val := by
    apply (com.inter_right (closed_records τ K ht hd σ)).eventually_forall_of_forall_eventually
    rintro x ⟨hx,h⟩
    have sp := continuous_snd.tendsto ((0:ℝ),x)
    have ep := continuous_fst.tendsto ((0:ℝ),x)
    by_cases zero : controls τ K x = 0
    · obtain ⟨good,gap⟩ := zero_ok τ K ht hd hs (valid x hx) (guard x hx) h zero
      have low := ((((cz τ).snd.subtype_val.add (cj τ).subtype_val).tendsto x).comp sp).add ep
      have high := ((cb τ).subtype_val.tendsto x).comp sp
      have ok := sp.eventually ((open_ok τ K ht hd σ).eventually_mem good)
      exact (ok.and (low.eventually_lt high (by simpa using gap))).mono fun _ v _ => v
    · have pos := norm_pos_iff.mpr zero
      exact (ep.eventually_lt (((cControls τ K).norm.tendsto x).comp sp) pos).mono
        fun _ h' small => (h'.not_ge small.le).elim
  obtain ⟨ε,he,unit,all⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (((gt_mem_nhds zero_lt_one : ∀ᶠ e : ℝ in 𝓝 0, e < 1).and near).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε,he,unit,fun x hx hits small => ?_⟩
  obtain ⟨good,gap⟩ := all x ⟨hx,hits⟩ small
  exact ⟨good,gap,target_eq τ K hd hs hits good⟩

end
end Tame.Ray.Split.Inputs

end
