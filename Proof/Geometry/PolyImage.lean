module
public import Polygonal
public import Intrexagon.PolyBranch

@[expose] public section
namespace WeakSakuma
open Set Topology Tame.Poly
noncomputable section

theorem Polygonal.iUnion {ι : Type} [Finite ι] (S : ι → Set R3)
    (h : ∀ i, Polygonal (S i)) : Polygonal (⋃ i, S i) := by
  have aux (s : Set ι) (fin : s.Finite) : Polygonal (⋃ i ∈ s, S i) := by
    induction s,fin using Set.Finite.induction_on with
    | empty => simpa using Polygonal.empty
    | @insert i s _ _ ih =>
      rw [biUnion_insert]
      exact (h i).union ih
  simpa using aux univ finite_univ

theorem affine_line_ext {f g : ℝ →ᵃ[ℝ] R3} {x y : ℝ} (hx : f x = g x) (hy : f y = g y)
    (n : x ≠ y) : f = g := by
  ext z : 1
  have e : AffineMap.lineMap x y ((z-x)/(y-x)) = z := by
    rw [AffineMap.lineMap_apply_module',smul_eq_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr n.symm),
      sub_add_cancel]
  rw [← e,f.apply_lineMap,g.apply_lineMap,hx,hy]

theorem polygonal_interval {f : ℝ → R3} (p : Form (Icc 0 1) f) (c : Continuous f) :
    Polygonal (f '' Icc 0 1) := by
  obtain ⟨A,fin,w⟩ := p
  let C := ⋃ a ∈ A, ⋃ b ∈ A, {t | a t = b t ∧ a ≠ b}
  have fc : C.Finite := by
    refine fin.biUnion fun a _ => fin.biUnion fun b _ => Set.Subsingleton.finite ?_
    exact fun x hx y hy => by_contra fun n => hx.2 (affine_line_ext hx.1 hy.1 n)
  suffices cut : ∀ B : Set ℝ, B.Finite → ∀ s u : ℝ, s < u → Icc s u ⊆ Icc (0:ℝ) 1 →
      (∀ t ∈ Ioo s u, t ∈ C → t ∈ B) → Polygonal (f '' Icc s u) from
    cut C fc 0 1 zero_lt_one Subset.rfl fun _ _ h => h
  intro B h
  induction B,h using Set.Finite.induction_on with
  | @insert x B _ _ ih =>
    intro s u su sub h
    by_cases m : x ∈ Ioo s u
    · rw [← Icc_union_Icc_eq_Icc m.1.le m.2.le,image_union]
      exact (ih s x m.1 ((Icc_subset_Icc_right m.2.le).trans sub) fun t ht e =>
        (h t ⟨ht.1,ht.2.trans m.2⟩ e).resolve_left ht.2.ne).union
        (ih x u m.2 ((Icc_subset_Icc_left m.1.le).trans sub) fun t ht e =>
          (h t ⟨m.1.trans ht.1,ht.2⟩ e).resolve_left ht.1.ne')
    exact ih s u su sub fun t ht e => (h t ht e).resolve_left (ne_of_mem_of_not_mem ht m)
  | empty =>
    intro s u su sub h
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr su
    obtain ⟨a,ma,e⟩ := w x (sub (Ioo_subset_Icc_self hx))
    let E (b : ℝ →ᵃ[ℝ] R3) := {t | f t = b t}
    have cl (b) : IsClosed (E b) := isClosed_eq c b.continuous_of_finiteDimensional
    let V := ⋃ b ∈ A \ {a}, E b
    have all : Ioo s u ⊆ E a := by
      have cover : Ioo s u ⊆ E a ∪ V := by
        intro t ht
        obtain ⟨b,k,r⟩ := w t (sub (Ioo_subset_Icc_self ht))
        by_cases d : b = a
        · exact Or.inl (d ▸ r)
        exact Or.inr (mem_biUnion ⟨k,d⟩ r)
      intro y hy
      by_contra no
      obtain ⟨t,ht,l,r⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo (E a) V
        (cl a) ((fin.sdiff).isClosed_biUnion fun b _ => cl b) cover
        ⟨x,hx,e⟩ ⟨y,hy,(cover hy).resolve_left no⟩
      obtain ⟨b,mb,hb⟩ := mem_iUnion₂.mp r
      exact h t ht (mem_biUnion mb.1 (mem_biUnion ma ⟨hb.symm.trans l,mb.2⟩))
    have eq := closure_minimal all (cl a)
    rw [closure_Ioo su.ne] at eq
    rw [image_congr (show EqOn f a (Icc s u) from fun _ t => eq t),
      ← segment_eq_Icc su.le,image_segment]
    exact Polygonal.segment _ _

end
end WeakSakuma
end
