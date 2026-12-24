module
public import PlaneTest

@[expose] public section
namespace WeakSakuma
open Set Function Radial Tame.Poly
noncomputable section

theorem PlaneTest.contains (c a b : R3) :
    ∃ p : PlaneTest, ∀ u v : ℝ, p.eval (c + u • a + v • b) = 0 := by
  let d : Bool → R3 := fun i => if i then a else b
  let V := Submodule.span ℝ (range d)
  have proper : V < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have h := finrank_le_of_span_eq_top (R := ℝ) (v := d) eq
    rw [Fintype.card_bool] at h
    have dim := r3_dim
    omega
  obtain ⟨L,ne,ker⟩ := V.exists_le_ker_of_lt_top proper
  have la : L a = 0 := ker (Submodule.subset_span (show a ∈ range d from ⟨true,rfl⟩))
  have lb : L b = 0 := ker (Submodule.subset_span (show b ∈ range d from ⟨false,rfl⟩))
  refine ⟨⟨⟨L,L c⟩,ne⟩,fun u v => ?_⟩
  simp [AffineTest.eval,la,lb]

theorem rim_planes {F : Domain → R3} (pl : Tame.Subdivision.WrapPL F) :
    ∃ S : Set PlaneTest, S.Finite ∧ ∀ s : T, ∀ y : Plane, ‖y‖ = 1 →
      ∃ p ∈ S, p.eval (F (s,y)) = 0 := by
  let D := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have z := Writes.ident D id
  obtain ⟨A,fin,w⟩ := pl.angle z.fst z.snd (isCompact_Icc.prod isCompact_Icc)
  let := fin.fintype
  choose p h using fun a : A =>
    PlaneTest.contains (a.val 0) (a.val.linear (1,0)) (a.val.linear (0,1))
  refine ⟨range p,finite_range _,fun s y hy => ?_⟩
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico s
  obtain ⟨a,i,e⟩ := w (t,squareRead y) ⟨⟨ht.1,ht.2.le⟩,(squareRead_right hy).1⟩
  change F ((t : T),rim (modOne (squareRead y))) = a (t,squareRead y) at e
  rw [squareRead_rim hy] at e
  refine ⟨_,mem_range_self (f := p) ⟨a,i⟩,?_⟩
  rw [e,plane_formula]
  exact h ⟨a,i⟩ _ _

end
end WeakSakuma
end
