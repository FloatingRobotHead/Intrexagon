module
public import LooseDisk
public import RimSlope
public import ConeAffine
public import ConeRim
public import InverseRim

@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {a : T → X} {U : Set X} {q : X → R3}

theorem LooseDisk.prescribe (D : LooseDisk q (range a) U) (ha : IsEmbedding a)
    (inj : Injective (q ∘ a)) {g : Plane → R3}
    (gf : Tame.Poly.Form (range rim) g) (edge : ∀ s, g (rim s) = q (a s)) :
    ∃ d : Plane → X, ContinuousOn d slab ∧ InjOn d slab ∧ Tame.Poly.Form slab (q ∘ d) ∧
      (∀ s, d (rim s) = a s) ∧ (∀ x, ‖x‖ < 1 → d x ∈ U) := by
  obtain ⟨d,cd,id',form,same,inside⟩ := D
  obtain ⟨k,ck,ik,mk,h⟩ := match_square_rim cd id' ha same
  have iq : InjOn q (range a) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    exact congrArg a (inj e)
  have iq' : InjOn (q ∘ d) (range rim) := by
    have maps : MapsTo d (range rim) (range a) := by
      rintro _ ⟨s,rfl⟩
      rw [← same]
      exact mem_range_self (f := d ∘ rim) s
    exact iq.comp (id'.mono rim_subset_slab) maps
  have fk := rim_inverse_form_on form iq' gf mk (by
    rintro _ ⟨s,rfl⟩
    rw [comp_apply,h,edge])
  obtain ⟨K,cK,iK,nK,bK,rK⟩ := extend_rim_map ck ik mk
  have zK : K 0 = 0 := norm_eq_zero.mp ((nK 0).trans norm_zero)
  have sK : MapsTo K slab slab := fun x hx => (nK x).trans_le hx
  refine ⟨d ∘ K,cd.comp cK.continuousOn sK,id'.comp iK.injOn sK,?_,?_,?_⟩
  · exact form.comp (cone_affine fk zK rK) sK
  · intro s
    rw [comp_apply,bK (mem_range_self s),h]
  · exact fun x hx => inside _ ((nK x).trans_lt hx)

end
end WeakSakuma
end
