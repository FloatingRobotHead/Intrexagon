module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Intrexagon.PolyRules

@[expose] public section
namespace Tame
open Set Metric Poly
noncomputable section
local notation "P" => ℝ × ℝ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem plane_approx {K : Set P} (cp : IsCompact K) (f : C(↥K,E))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (F : P → E) (r : C(P,ℝ)), Continuous F ∧
      (∃ S : Set (P →ᵃ[ℝ] E), S.Finite ∧ ∀ x, ∃ a ∈ S, F x = a x) ∧
      ∀ x : K, ‖F x.val - r x • f x‖ < r x * ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp cp
  obtain ⟨δ,hd,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε he
  obtain ⟨s,cov⟩ := cp.elim_finite_subcover (fun y : K => ball y.val δ)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hd⟩)
  let w (y : K) (x : P) := max 0 (δ - ‖x - y.val‖)
  let T (y : K) (x : P) := w y x • f y
  have cw (y : K) : Continuous (w y) :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  let r : C(P,ℝ) := ⟨fun x => ∑ y ∈ s, w y x,continuous_finsetSum _ (fun y _ => cw y)⟩
  refine ⟨∑ y ∈ s, T y,r,?_,?_,?_⟩
  · exact Finset.sum_induction T Continuous (fun _ _ a b => a.add b)
      continuous_const (fun y _ => (cw y).smul continuous_const)
  · apply Finset.sum_induction T
      (fun G => ∃ A : Set (P →ᵃ[ℝ] E), A.Finite ∧ ∀ x, ∃ a ∈ A, G x = a x)
    · rintro F G ⟨A,i,u⟩ ⟨B,j,v⟩
      refine ⟨_,i.image2 (· + ·) j,fun x => ?_⟩
      obtain ⟨a,ma,e⟩ := u x
      obtain ⟨b,mb,t⟩ := v x
      exact ⟨a+b,mem_image2_of_mem ma mb,congrArg₂ (· + ·) e t⟩
    · exact ⟨{0},finite_singleton _,fun _ => ⟨0,rfl,rfl⟩⟩
    intro y _
    have form : Form univ (w y) := (Writes.const _ id 0).mx ((Writes.const _ id δ).sub
      ((Writes.ident _ id).sub (Writes.const _ id y.val)).norm2)
    obtain ⟨A,i,u⟩ := form
    let g := (LinearMap.toSpanSingleton ℝ E (f y)).toAffineMap
    refine ⟨_,i.image g.comp,fun x => ?_⟩
    obtain ⟨a,m,e⟩ := u x (mem_univ _)
    exact ⟨g.comp a,mem_image_of_mem _ m,congrArg g e⟩
  intro x
  obtain ⟨a,ha,near⟩ := mem_iUnion₂.mp (cov x.property)
  have nn (y : K) : 0 ≤ w y x.val := le_max_left _ _
  have pos : 0 < w a x.val := by
    rw [mem_ball,dist_eq_norm] at near
    exact (sub_pos.mpr near).trans_le (le_max_right _ _)
  change ‖(∑ y ∈ s, T y) x.val - (∑ y ∈ s, w y x.val) • f x‖ < (∑ y ∈ s, w y x.val) * ε
  rw [Finset.sum_apply,Finset.sum_smul,←Finset.sum_sub_distrib,Finset.sum_mul]
  have bound (y : K) (hy : 0 < w y x.val) :
      ‖T y x.val - w y x.val • f x‖ < w y x.val * ε := by
    have d : ‖x.val - y.val‖ < δ := sub_pos.mp ((lt_max_iff.mp hy).resolve_left (lt_irrefl _))
    have close : dist y x < δ := by rw [dist_comm]; exact (dist_eq_norm x.val y.val).trans_lt d
    unfold T
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (nn y)]
    exact mul_lt_mul_of_pos_left ((dist_eq_norm (f y) (f x)).symm.trans_lt (small close)) hy
  refine (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum ?_ ⟨a,ha,bound a pos⟩)
  intro y _
  rcases (nn y).eq_or_lt with e|p
  · simp [T,←e]
  exact (bound y p).le

end
end Tame
