module
public import ClipBlend

@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem chord_ratio (a b : E) (ne : a ≠ b) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1-t) • a + t • b - a‖ / ‖b-a‖ = t := by
  rw [← AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module',
    add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ht,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne.symm))]

theorem paste_blend [Fintype J] {Z : Set E} (a b : J → E)
    (cover : Z = ⋃ i, segment ℝ (a i) (b i)) (ne : ∀ i, a i ≠ b i)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i) (G : E → E) :
    ∃ L : E × ℝ → E, ContinuousOn L (Z ×ˢ Icc (-1:ℝ) 1) ∧
      (∀ x ∈ Z, L (x,0) = 0) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ r ∈ Icc (-1:ℝ) 1,
        L ((1-t) • a i + t • b i,r) = blend t r (G (a i)) (G (b i)) := by
  classical
  let S (i : J) := segment ℝ (a i) (b i) ×ˢ Icc (-1:ℝ) 1
  let g (i : J) (p : E × ℝ) :=
    blend (‖p.1 - a i‖ / ‖b i - a i‖) p.2 (G (a i)) (G (b i))
  have c (i : J) : Continuous (g i) := by
    unfold g blend cut
    fun_prop
  have endpoint (i j : J) (h : i ≠ j) (p : E × ℝ) (hi : p ∈ S i) (hj : p ∈ S j) :
      g i p = p.2 • G p.1 := by
    rcases p with ⟨x,r⟩
    have hr : r ∈ Icc (-1:ℝ) 1 := hi.2
    rcases meet i j h x hi.1 hj.1 with rfl | rfl
    · simp [g,blend,cut_zero]
    have eq := cut_one hr
    have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne i).symm)
    simp [g,div_self nz,blend,eq]
  let L : E × ℝ → E := fun p => if h : ∃ i, p ∈ S i then g h.choose p else 0
  have agree (i : J) : EqOn L (g i) (S i) := by
    intro p hp
    have h : ∃ i, p ∈ S i := ⟨i,hp⟩
    unfold L
    rw [dite_eq_left h]
    by_cases e : h.choose = i
    · rw [e]
    exact (endpoint _ _ e p h.choose_spec hp).trans
      (endpoint _ _ (Ne.symm e) p hp h.choose_spec).symm
  have closed (i : J) : IsClosed (S i) := by
    unfold S
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed.prod isClosed_Icc
  have rule (i : J) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) :
      L ((1-t) • a i + t • b i,r) = blend t r (G (a i)) (G (b i)) := by
    have m : ((1-t) • a i + t • b i,r) ∈ S i :=
      ⟨⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩,hr⟩
    rw [agree i m]
    simp only [g,chord_ratio _ _ (ne i) ht.1]
  refine ⟨L,?_,?_,rule⟩
  · rw [cover,iUnion_prod_const]
    exact (locallyFinite_of_finite S).continuousOn_iUnion closed
      (fun i => (c i).continuousOn.congr (agree i))
  · intro x hx
    rw [cover] at hx
    obtain ⟨i,h⟩ := mem_iUnion.mp hx
    rw [segment_eq_image] at h
    obtain ⟨t,ht,rfl⟩ := h
    have hz : cut t 0 = 0 := by
      rw [cut,min_eq_left ht.1,max_eq_right (neg_nonpos.mpr ht.1)]
    rw [rule i t ht 0 (by constructor <;> norm_num)]
    simp [blend,hz]

end
end WeakSakuma.Position
end
