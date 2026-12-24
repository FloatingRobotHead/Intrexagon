module

public import StrongFieldBasic
public import EqualSignsNear

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot} {P : Set Space}
    {Z : Set FourPoints} {α : FourPoints → ℝ} {ε : ℝ}

private theorem mixField_bound {G H : Field} (he : 0 < ε)
    (small : ∀ i z, ‖G i z‖ ≤ ε/2) (ch : ∀ i, Continuous (H i)) (cz : IsCompact Z)
    (unit : ∀ v, α v ∈ Icc 0 1) (zero : ∀ v, v ∉ Z → α v = 0) (K : Knot) :
    ∃ C > 0, ∀ e : ℝ, |e| < C → ∀ i v s, s ∈ Icc 0 (lastStation K) →
      ‖mixField α G H e i (v,s)‖ ≤ ε := by
  have compact := cz.prod (isCompact_Icc (a := 0) (b := lastStation K))
  choose R pos bound using fun i => (compact.image (ch i)).isBounded.exists_pos_norm_le
  let M := max (R false) (R true)
  have hm : 0 < M := (pos false).trans_le (le_max_left _ _)
  refine ⟨(ε/2)/M,div_pos (half_pos he) hm,?_⟩
  intro e le i v s hs
  by_cases hv : v ∈ Z
  · have b : R i ≤ M := by
      cases i
      · exact le_max_left _ _
      exact le_max_right _ _
    have h : ‖e • H i (v,s)‖ ≤ ε/2 := by
      rw [norm_smul,Real.norm_eq_abs]
      have hb := (bound i _ (mem_image_of_mem _ (Set.mk_mem_prod hv hs))).trans b
      exact (mul_le_mul_of_nonneg_left hb (abs_nonneg e)).trans ((lt_div_iff₀ hm).mp le).le
    have sub := (norm_sub_le _ _).trans ((add_le_add h (small i (v,s))).trans_eq (add_halves ε))
    rw [mixField,norm_smul_of_nonneg (unit v).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unit v).2).trans sub
  simpa [mixField,zero v hv] using he.le

theorem combinedField (D : ConeTest K) (E : PlaneEquation P)
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (he : 0 < ε) {r : Space → ℝ} (cr : Continuous r)
    (bound : ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖D.shiftFrame E.n (fun _ => r) i x s‖ ≤ ε/2)
    (ca : Continuous α) (cz : IsCompact Z) (unit : ∀ v, α v ∈ Icc 0 1) (zero : ∀ v, v ∉ Z → α v = 0) :
    ∃ F : ℝ → Field, (∀ i, Continuous (fun t : ℝ × FourPoints × ℝ => F t.1 i t.2)) ∧
      (∀ e i, Continuous (F e i)) ∧
      (∀ e z, z ∈ D.shifted (F e) 1 →
        D.AdjustedHits E.n (fun _ y => α (vertices K D.w z.1) * r y)
          (D.oppField E) (α (vertices K D.w z.1)*e) z) ∧
      (∀ i v, v ∉ Z → ∀ e s, F e i (v,s) = 0) ∧
      ∃ C > 0, ∀ e : ℝ, |e| < C → ∀ i v s, s ∈ Icc 0 (lastStation K) → ‖F e i (v,s)‖ ≤ ε := by
  obtain ⟨G,cg,small,eg⟩ := D.shiftField seam E.n (r := fun _ => r) (fun _ => cr) (half_pos he) bound
  have ch := D.oppField_cont E
  obtain ⟨C,hc,limit⟩ := mixField_bound (H := D.oppField E) he small ch cz unit zero K
  refine ⟨mixField α G (D.oppField E),?_,?_,D.mixField_hits eg α,?_,C,hc,limit⟩
  · intro i
    exact (ca.comp continuous_snd.fst).smul
      ((continuous_fst.smul ((ch i).comp continuous_snd)).sub ((cg i).comp continuous_snd))
  · intro e i
    exact (ca.comp continuous_fst).smul (((continuous_const (y := e)).smul (ch i)).sub (cg i))
  intro i v out e s
  simp only [mixField,zero v out,zero_smul]

end
end Tame.Ray.Box.ConeTest

end
