module

public import Intrexagon.BrownHeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture
variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {g : A × I → X}

def middle (A : Type*) : Set (A × I) := {p | 0 < p.2.val ∧ p.2.val < 1}

structure Collar (g : A × I → X) : Prop where
  emb : IsClosedEmbedding g
  op : IsOpen (g '' middle A)

theorem on_image {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {e : Z → X}
    {f : X → Y} (i : IsEmbedding e) (c : Continuous (f ∘ e)) : ContinuousOn f (range e) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact i.toHomeomorph.isQuotientMap.continuous_iff.mpr c

namespace Collar
open scoped Classical
variable (k : Collar g)

theorem phase (k : Collar g) :
    ∃ p : X → T, Continuous p ∧ (∀ z, p (g z) = modOne z.2.val) ∧
      ∀ x ∉ g '' middle A, p x = 0 := by
  let p (x : X) : T := if e : x ∈ range g then modOne e.choose.2.val else 0
  have l (z) : p (g z) = modOne z.2.val := by
    have m := mem_range_self (f := g) z
    simp only [p,dite_eq_left m,k.emb.injective m.choose_spec]
  have r (x) (n : x ∉ g '' middle A) : p x = 0 := by
    by_cases t : x ∈ range g
    · obtain ⟨z,rfl⟩ := t
      rw [l]
      have a : z ∉ middle A := fun u => n (mem_image_of_mem _ u)
      rcases z.2.property.1.eq_or_lt with b|b
      · rw [← b]; simp [modOne]
      have e := z.2.property.2.eq_or_lt.resolve_right fun h => a ⟨b,h⟩
      rw [e]; exact AddCircle.coe_period (1:ℝ)
    exact dite_eq_right t
  refine ⟨p,?_,l,r⟩
  have c : ContinuousOn p (range g) := on_image k.emb.isEmbedding
    ((modOne_cont.comp continuous_snd.subtype_val).congr (fun z => (l z).symm))
  have d : ContinuousOn p (g '' middle A)ᶜ :=
    continuousOn_const.congr fun x m => r _ m
  have all : range g ∪ (g '' middle A)ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    exact or_iff_not_imp_right.mpr fun h => image_subset_range _ _ (not_not.mp h)
  rw [← continuousOn_univ,← all]
  exact c.union_of_isClosed d k.emb.isClosed_range k.op.isClosed_compl

theorem separate [ConnectedSpace A] (k : Collar g) (h : Heights X) :
    ∃ t : X → ℝ, Continuous t ∧ (∀ z, t (g z) = z.2.val) ∧
      ∀ x ∉ g '' middle A, t x ≤ 0 ∨ 1 ≤ t x := by
  obtain ⟨p,c,l,r⟩ := k.phase
  obtain ⟨a,b,e⟩ := h p c
  let d (z : A × I) := a (g z) - z.2.val
  have cd : Continuous d := (b.comp k.emb.continuous).sub continuous_snd.subtype_val
  have z (u) : modOne (d u) = 0 := mod_sub ((e _).trans (l _))
  obtain ⟨u⟩ := (inferInstance : Nonempty (A × I))
  have same (v) : d v = d u := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp cd
    (fun w t => (z w).trans (z t).symm) _ _
  refine ⟨fun x => a x - d u,b.sub continuous_const,?_,?_⟩
  · intro v
    rw [← same v]
    unfold d; ring
  intro x m
  have q : modOne (a x - d u) = 0 := (mod_sub_zero (z u)).trans ((e x).trans (r x m))
  obtain ⟨n,i⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp q
  dsimp only
  rw [← i,zsmul_eq_mul,mul_one]
  rcases le_or_gt n 0 with s|s
  · exact Or.inl (by exact_mod_cast s)
  exact Or.inr (by exact_mod_cast (show (1:ℤ) ≤ n by omega))

end Collar
end
end Tame.Brown

end
