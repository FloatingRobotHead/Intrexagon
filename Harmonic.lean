module

public import Milnor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option autoImplicit false

namespace Tame
open Set Direct Polynomial Complex

theorem section_degree (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
    {ι : Type} (f : ι → Space) (z : ι → ℂ) (q : Space)
    (cover : range K.curve ⊆ insert q (range f)) (n : ℕ)
    (rep : ∀ H : Form, ∀ s : ℝ, ∃ P : ℂ[X], P.natDegree ≤ n ∧
      ∀ u, H (f u) = s ↔ P.eval (z u) = 0) : 6 ≤ n := by
  classical
  obtain ⟨t,o,m,tr⟩ := A K kn
  obtain ⟨H,r,z⟩ := steep tr

  obtain ⟨a,b,c,d,e,g⟩ := z
  obtain ⟨s,⟨lo,hi⟩,out⟩ :=
    (Ioo_infinite (lt_min a (lt_min c e))).exists_notMem_finite (finite_singleton (H q))
  have alt : Zigzag (K.curve ∘ t) H s := by
    simp only [Zigzag]
    simp only [lt_min_iff] at hi
    exact ⟨hi.1,b.trans lo,hi.2.1,d.trans lo,hi.2.2,g.trans lo⟩
  obtain ⟨_,x,hx,sep⟩ := six_at K t o m alt
  obtain ⟨P,b,ev⟩ := rep H s
  have witness : ∃ y ∈ range f, H y ≠ s := by
    rcases cover (mem_range_self (f:=K.curve) (t 0)) with m₀|m₀
    · rcases cover (mem_range_self (f:=K.curve) (t 1)) with m₁|m₁
      · exact ((vertices_distinct tr.1).ne (by decide : (0:Fin 6) ≠ 1) (m₀.trans m₁.symm)).elim
      exact ⟨_,m₁,alt.2.1.ne⟩
    exact ⟨_,m₀,alt.1.ne'⟩
  obtain ⟨_,⟨u,rfl⟩,off⟩ := witness
  have nz : P ≠ 0 := by
    rintro rfl
    exact off ((ev u).mpr (by simp))
  have on (i) : x i ∈ range f := by
    rcases cover (hx i).1 with eq|mem
    · exact (out ((show H (x i) = s from (hx i).2).symm.trans (congrArg H eq))).elim
    exact mem
  choose w hw using on
  have inj : Function.Injective (z ∘ w) := by
    intro i j eq
    apply sep
    suffices x i = x j by simp only [this]
    rw [← hw, ← hw]
    ext k
    obtain ⟨Q,_,e⟩ := rep (EuclideanSpace.projₗ k) (f (w j) k)
    apply (e (w i)).mpr
    rw [show z (w i) = z (w j) from eq]
    exact (e (w j)).mp rfl
  have sub : Finset.univ.image (z ∘ w) ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr ((ev (w i)).mp (by rw [hw]; exact (hx i).2)))
  have bound := (Finset.card_le_card sub).trans
    (P.roots.toFinset_card_le.trans (P.card_roots'.trans b))
  simpa [Finset.card_image_of_injective _ inj] using bound

theorem lift_degree (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
    {ι : Type} (f : ι → Space) (z : ι → ℂ) (q : Space)
    (cover : range K.curve ⊆ insert q (range f))
    (n : ℕ) (D : ℂ[X]) (deg : D.natDegree ≤ n) (nz : ∀ t, D.eval (z t) ≠ 0)
    (lift : ∀ H : Form, ∃ N : ℂ[X], N.natDegree ≤ n ∧
      ∀ t, N.eval (z t) = D.eval (z t) * H (f t)) : 6 ≤ n := by
  apply section_degree A K kn f z q cover
  intro H s
  obtain ⟨N,h,e⟩ := lift H
  refine ⟨N - C (s : ℂ) * D, (natDegree_sub_le _ _).trans (max_le h ?_),fun t => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans deg
  rw [eval_sub,eval_mul,eval_C,e,sub_eq_zero,mul_comm (s : ℂ)]
  simp [mul_right_inj' (nz t)]

theorem rational_degree (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
    {ι : Type} (f : ι → Space) (z : ι → ℂ) (q : Space)
    (cover : range K.curve ⊆ insert q (range f))
    (n : ℕ) (D : ℂ[X]) (deg : D.natDegree ≤ n) (nz : ∀ t, D.eval (z t) ≠ 0)
    (N : Fin 3 → ℂ[X]) (bd : ∀ j, (N j).natDegree ≤ n)
    (coords : ∀ t j, (N j).eval (z t) = D.eval (z t) * f t j) : 6 ≤ n := by
  apply lift_degree A K kn f z q cover n D deg nz
  intro H
  let e (j : Fin 3) : Space := EuclideanSpace.single j 1
  have expand (x : Space) : x = ∑ j, x j • e j := by
    ext k
    change x k = (EuclideanSpace.projₗ k : Form) (∑ j, x j • e j)
    simp [map_sum,e,EuclideanSpace.projₗ]
  refine ⟨∑ j, C (H (e j) : ℂ) * N j, natDegree_sum_le_of_forall_le _ _ ?_, fun t => ?_⟩
  · exact fun i _ => (natDegree_C_mul_le _ _).trans (bd i)
  rw [eval_finsetSum,expand (f t),map_sum,ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,coords,map_smul,smul_eq_mul,ofReal_mul]
  ring

theorem harmonic_degree (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
    (d : ℕ) (a b : ℕ → Space)
    (cover : range K.curve ⊆ range (fun t : ℝ => ∑ j ∈ Finset.range (d+1),
      (Real.cos ((j:ℕ)*t) • a j + Real.sin ((j:ℕ)*t) • b j))) : 3 ≤ d := by
  let z (t : ℝ) := cexp (t*I)
  suffices 6 ≤ 2*d by omega
  apply lift_degree A K kn _ z 0 (cover.trans (subset_insert _ _)) (2*d) (X^d) (by simp; omega)
    (fun t => by simp [z,exp_ne_zero])
  intro H
  let P (j : ℕ) : ℂ[X] :=
    C ((H (a j) - I * H (b j))/2) * X^(d+j) +
    C ((H (a j) + I * H (b j))/2) * X^(d-j)
  refine ⟨∑ j ∈ Finset.range (d+1), P j, natDegree_sum_le_of_forall_le _ _ ?_,fun t => ?_⟩
  · intro j hj
    have := Finset.mem_range.mp hj
    exact natDegree_add_le_of_degree_le
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
  rw [eval_finsetSum,eval_pow,eval_X,map_sum,ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have neg : z t ≠ 0 := exp_ne_zero _
  simp only [P,eval_add,eval_mul,eval_C,eval_pow,eval_X,map_add,map_smul,smul_eq_mul,
    ofReal_add,ofReal_mul,ofReal_cos,ofReal_sin,ofReal_natCast]
  rw [pow_add,pow_sub₀ _ neg hjd]
  unfold z Complex.cos Complex.sin
  rw [neg_mul,exp_neg,mul_assoc,exp_nat_mul]
  ring

end Tame

end
