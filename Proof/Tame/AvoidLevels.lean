module

public import FamilyAvoid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set
noncomputable section

theorem avoid_levels {B ι : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [Countable ι] (g : B → ℝ) (hg : Continuous g) {L : ι → ℝ}
    (hL : ∀ i, 0 < L i) (S : ι → Set B)
    (hc : ∀ i, IsCompact (S i)) (hd : ∀ i, IsTotallyDisconnected (S i)) :
    ∃ f : C(B, ℝ), (∀ x, f x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ i x, x ∈ S i → g x * f x ≠ L i := by
  let P (i) := {z : B × ℝ | g z.1 * z.2 ≠ L i}
  have op (i) : IsOpen (P i) :=
    (isClosed_eq ((hg.comp continuous_fst).mul continuous_snd)
      (continuous_const (y := L i))).isOpen_compl
  have den (i x) (_ : x ∈ S i) : Dense {e : ℝ | (x,e) ∈ P i} := by
    apply (dense_compl_singleton (L i / g x)).mono
    intro e ne eq
    have nz : g x ≠ 0 := left_ne_zero_of_mul ((show g x * e = L i from eq).symm ▸ (hL i).ne')
    exact ne ((eq_div_iff nz).mpr ((mul_comm e _).trans eq))
  have dense := dense_families S P hc hd op den
  obtain ⟨f,near,avoids⟩ := Metric.dense_iff.mp dense (ContinuousMap.const B 1)
    (1/4) (by norm_num)
  refine ⟨f,fun x => ?_,avoids⟩
  have h : dist (f x) (1:ℝ) < 1/4 :=
    (ContinuousMap.dist_lt_iff (f := f) (g := ContinuousMap.const B 1)
      (by norm_num : (0:ℝ) < 1/4)).mp near x
  rw [Real.dist_eq,abs_lt] at h
  constructor <;> linarith

end
end Tame

end
