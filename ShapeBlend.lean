module

public import ShapeBounds
public import ConeTags
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split
noncomputable section

private theorem Budget.smul {τ a b : ℝ} {E : Errors τ} {K : Knot}
    (h : Budget K E a) (m : b ∈ Icc (0 : ℝ) 1) : Budget K (b • E) a := by
  intro i x r hr
  simp only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg m.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) m.2) (h i x r hr)

private theorem weight {A U : Set PairLevel} (ac : IsClosed A) (u : U ∈ 𝓝ˢ A) :
    ∃ w : C(PairLevel,ℝ), EqOn w 1 A ∧ EqOn w 0 Uᶜ ∧ ∀ l, w l ∈ Icc 0 1 := by
  obtain ⟨w,e,h,l⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := U)).isClosed_compl ac
    (disjoint_compl_left_iff_subset.mpr (subset_interior_iff_mem_nhdsSet.mpr u))
  exact ⟨w,h,e.mono (compl_subset_compl.mpr interior_subset),l⟩

theorem blend_shapes {τ a : ℝ} (T : ℕ → PairLevel) (inj : Function.Injective T)
    (s : Finset ℕ) (q : ℕ → Shape) (safe : ∀ n, (q n).Safe a) (E : ℕ → Errors τ)
    (ce : ∀ n i, Continuous (E n i).uncurry)
    (se : ∀ n i d u, E n i (topEdge d,u) = E n i (bottom d,u))
    {K : Knot} {tol : Shape → ℝ} (pos : ∀ q : Shape, q.Safe a → 0 < tol q)
    (be : ∀ n, Budget K (E n) (tol (q n))) :
    ∃ f : Schedule τ, (∀ n ∈ s, f.q (T n) = q n ∧ f.E (T n) = E n) ∧
      ∀ l, (f.q l).Safe a ∧ Budget K (f.E l) (tol (f.q l)) := by
  let X := T '' (s : Set ℕ)
  have fin : X.Finite := s.finite_toSet.image T
  let _ : Finite X := fin.to_subtype
  let tag (x : X) := Function.invFun T x.val
  obtain ⟨S,w,mem,c,p,u,near⟩ := ConeTest.tag_weights fin.isCompact tag
    (fun _ => isOpen_discrete _) 0
  let avg (z : ℕ → ℝ) (l : PairLevel) := ∑ i ∈ S, w i l • z i
  have ac (z) : Continuous (avg z) :=
    continuous_finsetSum _ fun i _ => (c i).smul continuous_const
  have ok (l) (z : ℕ → ℝ) {I : Set ℝ} (h : Convex ℝ I) (m : ∀ i, z i ∈ I) :
      avg z l ∈ I := h.sum_mem (fun i _ => p l i) (u l) (fun i _ => m i)
  let Q (l) : Shape :=
    ⟨avg (fun i => (q i).p) l,avg (fun i => (q i).μ) l,
      ⟨avg (fun i => (q i).κ.val) l,ok l _ (convex_Icc 0 1) (fun i => (q i).κ.property)⟩⟩
  have good (l) : (Q l).Safe a := by
    refine ⟨ok l _ (convex_Ioo _ _) (fun i => (safe i).1),
      ok l (fun i => (q i).p) (convex_Iio (1/2)) (fun i => mem_Iio.mpr (safe i).2.1),
      ok l (fun i => (q i).μ) (convex_Ioi 0) (fun i => (safe i).2.2.1),?_,
      ok l _ (convex_Ioo _ _) (fun i => (safe i).2.2.2.2.1),
      ok l (fun i => (q i).κ.val) (convex_Iio (1/2)) (fun i => mem_Iio.mpr (safe i).2.2.2.2.2)⟩
    have d := ok l (fun i => (q i).p-2*(q i).μ) (convex_Ioi 0)
      (fun i => sub_pos.mpr (safe i).2.2.2.1)
    simpa only [mem_Ioi,Q,avg,mul_sub,Finset.sum_sub_distrib,sub_pos,
      smul_eq_mul,mul_left_comm _ (2:ℝ),← Finset.mul_sum] using d
  let B (l) : Errors τ := fun j x r => ∑ i ∈ S, w i l • E i j x r
  have agree (x : X) : ∀ᶠ l in 𝓝 x.val, Q l = q (tag x) ∧ B l = E (tag x) := by
    filter_upwards [near x] with l h
    constructor
    · simp [Q,avg,h,mem]
    funext j y r
    simp [B,h,ite_smul,mem]
  let U := {l | ∃ i, Q l = q i ∧ B l = E i}
  have nh : U ∈ 𝓝ˢ X := mem_nhdsSet_iff_forall.mpr fun x hx =>
    (agree ⟨x,hx⟩).mono fun _ e => ⟨_,e⟩
  obtain ⟨g,on,off,b⟩ := weight fin.isClosed nh
  let f : Schedule τ := {
    q := Q
    E l := g l • B l
    cp := ac _
    cm := ac _
    ck := (ac _).subtype_mk _
    cont j := (g.continuous.comp continuous_fst).smul
      (continuous_finsetSum _ fun i _ =>
        ((c i).comp continuous_fst).smul ((ce i j).comp continuous_snd))
    seam l i d u := by simp only [Pi.smul_apply,B,se] }
  refine ⟨f,?_,fun l => ⟨good l,?_⟩⟩
  · intro i hi
    have m : T i ∈ X := mem_image_of_mem _ hi
    have e := (agree ⟨T i,m⟩).self_of_nhds
    simpa only [f,on m,Pi.one_apply,one_smul,tag,Function.leftInverse_invFun inj i] using e
  by_cases a : l ∈ U
  · obtain ⟨i,q',e⟩ := a
    dsimp only [f]
    rw [q',e]
    exact (be i).smul (b l)
  dsimp only [f]
  rw [show g l = 0 from off a,zero_smul]
  exact fun _ _ _ _ => by simpa using pos _ (good l)

end
end Tame.Ray.Box

end
