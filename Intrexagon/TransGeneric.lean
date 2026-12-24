module

public import Intrexagon.TransFinite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {S T : Set R3} {x y : R3} {k l : Code}

theorem hyperplane_avoid (L : R3 →ₗ[ℝ] ℝ) (h : L ≠ 0) (c : ℝ) :
    Dense {x | L x ≠ c} := by
  rw [dense_iff_inter_open]
  intro U o m
  obtain ⟨x,t⟩ := m
  by_cases e : L x = c
  · have a : ∃ v, L v ≠ 0 := by
      by_contra! p
      exact h (LinearMap.ext p)
    obtain ⟨v,n⟩ := a
    have w : Continuous (fun r : ℝ => r • v + x) :=
      (continuous_id.smul continuous_const).add continuous_const
    obtain ⟨s,j,p⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually ((w.tendsto 0).eventually
      (show U ∈ 𝓝 ((0:ℝ) • v + x) by simpa using o.mem_nhds t))).exists
    refine ⟨_,p,?_⟩
    change L (s • v + x) ≠ c
    rw [map_add,map_smul,smul_eq_mul,e]
    exact fun l => mul_ne_zero j.ne' n (by linarith)
  exact ⟨x,t,e⟩

def Good (k l : Code) (v : R3) :=
  ∀ x ∈ locus k, ∀ y ∈ locus l, x-y = v → tangent k ⊔ tangent l = ⊤

theorem avoid_pair (k l : Code) :
    ∃ U, IsOpen U ∧ Dense U ∧ ∀ v ∈ U, Good k l v := by
  by_cases t : tangent k ⊔ tangent l = ⊤
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ _ _ _ _ _ => t⟩
  rcases (locus k).eq_empty_or_nonempty with a|⟨x,m⟩
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ z h => (notMem_empty z (a ▸ h)).elim⟩
  rcases (locus l).eq_empty_or_nonempty with a|⟨y,n⟩
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ _ _ z h => (notMem_empty z (a ▸ h)).elim⟩
  obtain ⟨L,h,p⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr t)
  refine ⟨{v | L v ≠ L (x-y)},isOpen_ne_fun L.continuous_of_finiteDimensional continuous_const,
    hyperplane_avoid L h _,?_⟩
  intro v b z r w s e
  have a : z-x ∈ tangent k ⊔ tangent l := Submodule.mem_sup_left (difference r m)
  have q : w-y ∈ tangent k ⊔ tangent l := Submodule.mem_sup_right (difference s n)
  have u : L ((z-x)-(w-y)) = 0 := p ((tangent k ⊔ tangent l).sub_mem a q)
  rw [show z-x-(w-y) = (z-w)-(x-y) by abel,map_sub,e,sub_eq_zero] at u
  exact (b u).elim

theorem generic {K B : Set Code} (p : K.Finite) (q : B.Finite) :
    Dense {v | ∀ k ∈ K, ∀ b ∈ B, Good k b v} := by
  have h (M : Set (Code × Code)) (f : M.Finite) :
      Dense {v | ∀ i ∈ M, Good i.1 i.2 v} := by
    induction M,f using Set.Finite.induction_on with
    | empty => simp
    | @insert i M _ _ ih =>
      obtain ⟨U,o,d,s⟩ := avoid_pair i.1 i.2
      refine (d.inter_of_isOpen_left ih o).mono ?_
      rintro v ⟨a,b⟩ j (e|t)
      · subst j; exact s _ a
      exact b _ t
  refine (h (K ×ˢ B) (p.prod q)).mono ?_
  intro v w k a b c
  exact w (k,b) ⟨a,c⟩

theorem generic_fit (p : Round S) (q : Round T) :
    Dense {v | ∀ x ∈ S, ∀ y ∈ T, x-y = v → ∃ k l E F,
      Fits S x k E ∧ Fits T y l F ∧ tangent k ⊔ tangent l = ⊤} := by
  obtain ⟨K,k,w⟩ := finite_tangents p
  obtain ⟨B,b,t⟩ := finite_tangents q
  refine (generic k b).mono ?_
  intro v h x u y j e
  obtain ⟨i,r,E,g⟩ := w _ u
  obtain ⟨l,a,F,f⟩ := t _ j
  exact ⟨i,l,E,F,g,f,h i r l a x g.here y f.here e⟩

theorem one_planar (t : tangent k ⊔ tangent l = ⊤) :
    2 ≤ Module.finrank ℝ (tangent k) ∨ 2 ≤ Module.finrank ℝ (tangent l) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (tangent k) (tangent l)
  rw [t,finrank_top] at h
  have := r3_dim
  omega

theorem unit_along {L : R3 →ₗ[ℝ] ℝ} (p : tangent k = LinearMap.ker L)
    (t : tangent k ⊔ tangent l = ⊤) {a : Piece} (h : a ∈ k.2) (i : Injective a) :
    ∃ v ∈ tangent l, L v = 1 := by
  have n : ¬ tangent l ≤ tangent k := by
    intro u
    rw [sup_eq_left.mpr u] at t
    have e := Submodule.finrank_mono (tangent_le h)
    rw [t,finrank_top] at e
    have := level_dim i
    have := r3_dim
    omega
  obtain ⟨v,b,m⟩ := Set.not_subset.mp (show ¬ (tangent l : Set R3) ⊆ tangent k from n)
  have z : L v ≠ 0 := by rw [p] at m; exact m
  exact ⟨_,(tangent l).smul_mem (L v)⁻¹ b,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ z]⟩

end
end Tame.Transverse

end
