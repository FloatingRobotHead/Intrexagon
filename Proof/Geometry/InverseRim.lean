module
public import PolyImage
public import Intrexagon.PolyInverse

@[expose] public section
namespace WeakSakuma
open Set Function Tame.Poly
noncomputable section

theorem rim_inverse_form_on {S : Set Plane} {d g : Plane → R3} {k : Plane → Plane}
    (form : Form slab d) (inj : InjOn d (range rim)) (gf : Form S g)
    (sub : MapsTo k S (range rim)) (eq : ∀ x ∈ S, d (k x) = g x) : Form S k := by
  let r := rim ∘ modOne
  let I := Icc (0:ℝ) 1
  obtain ⟨A,fin,w⟩ := form.comp rim_unit (fun _ _ => (rim_norm _).le)
  have pick (a : A) : ∃ b : R3 →ᵃ[ℝ] ℝ, ∀ t ∈ I, d (r t) = a.val t →
      b (d (r t)) ∈ I ∧ r (b (d (r t))) = r t := by
    by_cases j : Injective a.val
    · obtain ⟨b,l⟩ := left_of_affine a.val j
      exact ⟨b,fun t m e => by rw [e,l]; exact ⟨m,rfl⟩⟩
    obtain ⟨x,y,e,n⟩ := not_injective_iff.mp j
    have ac : a.val = AffineMap.const ℝ ℝ (a.val y) := affine_line_ext e rfl n
    by_cases h : ∃ u ∈ I, d (r u) = a.val u
    · obtain ⟨u,m,l⟩ := h
      refine ⟨AffineMap.const ℝ R3 u,fun t _ q => ⟨m,?_⟩⟩
      apply inj (mem_range_self _) (mem_range_self _)
      change d (r u) = d (r t)
      rw [l,q,ac]
      rfl
    exact ⟨0,fun t m q => (h ⟨t,m,q⟩).elim⟩
  choose b hb using pick
  let := fin.fintype
  have rev : Writes I (d ∘ r) r := by
    obtain ⟨B,f,u⟩ := rim_unit
    refine ⟨image2 (fun a p => p.comp (b a)) univ B,finite_univ.image2 _ f,?_⟩
    intro t m
    obtain ⟨a,i,j⟩ := w t m
    obtain ⟨l,e⟩ := hb ⟨a,i⟩ t m j
    obtain ⟨p,k,o⟩ := u _ l
    exact ⟨_,mem_image2.mpr ⟨⟨a,i⟩,mem_univ _,p,k,rfl⟩,e.symm.trans o⟩
  let t := squareRead ∘ k
  have e (x) (h : x ∈ S) : t x ∈ I ∧ r (t x) = k x := by
    have n : ‖k x‖ = 1 := by obtain ⟨s,m⟩ := sub h; rw [← m,rim_norm]
    exact ⟨(squareRead_right n).1,squareRead_rim n⟩
  have v := rev.reparam (show MapsTo t S I from fun x h => (e x h).1)
  exact gf.trans ((v.move fun x h => (congrArg d (e x h).2).trans (eq x h)).congr
    fun x h => (e x h).2)

end
end WeakSakuma
end
