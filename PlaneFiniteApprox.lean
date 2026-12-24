module
public import PlaneApprox
public import PlanePerturb

@[expose] public section
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)

theorem plane_finite_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : 2 ≤ Module.finrank ℝ E)
    {K : Set P} (cp : IsCompact K) (f : C(↥K,E)) {ε : ℝ} (he : 0 < ε) :
    ∃ F : P → E, Continuous F ∧ {x | F x = 0}.Finite ∧
      (∀ x, F x = 0 → Module.finrank ℝ E = 2) ∧
      ∀ x : K, dist (F x.val) (f x) < ε := by
  obtain ⟨F,r,cf,pl,ap⟩ := plane_approx cp f he
  have : CompactSpace K := isCompact_iff_compactSpace.mp cp
  have cr := r.continuous.comp (continuous_subtype_val (p := (· ∈ K)))
  have c : Continuous (fun x : K => r x * ε - ‖F x.val - r x • f x‖) :=
    (cr.mul continuous_const).sub
      (((cf.comp continuous_subtype_val).sub (cr.smul f.continuous)).norm)
  obtain ⟨δ,pos,lower⟩ := isCompact_univ.exists_forall_le' c.continuousOn
    (fun x _ => sub_pos.mpr (ap x))
  obtain ⟨p,small,fin,rank⟩ := plane_perturb dim F pl pos
  let w (x : P) := max (δ / ε) (r x)
  have posw (x) : 0 < w x := (div_pos pos he).trans_le (le_max_left _ _)
  have nz (x : P) : (w x)⁻¹ • (F x - p) = 0 ↔ F x = p := by
    rw [smul_eq_zero,or_iff_right (inv_ne_zero (posw x).ne'),sub_eq_zero]
  refine ⟨fun x => (w x)⁻¹ • (F x - p),
    ((continuous_const.max r.continuous).inv₀ (fun x => (posw x).ne')).smul
      (cf.sub continuous_const),
    fin.subset (fun x h => (nz x).mp h),fun x h => rank x ((nz x).mp h),?_⟩
  intro x
  have m := lower x (mem_univ _)
  have e : w x.val = r x := max_eq_right ((div_le_iff₀ he).mpr
    (m.trans (sub_le_self _ (norm_nonneg _))))
  rw [dist_eq_norm,← inv_smul_smul₀ (posw x.val).ne' (f x),← smul_sub,
    norm_smul_of_nonneg (inv_nonneg.mpr (posw x.val).le),inv_mul_lt_iff₀ (posw x.val),e,sub_right_comm]
  exact (norm_sub_le _ _).trans_lt (lt_sub_iff_add_lt'.mp (small.trans_le m))

end Tame
