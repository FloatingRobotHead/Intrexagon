module
public import PLFace

@[expose] public section
namespace WeakSakuma
open Tame.Poly Set Topology Function Radial Metric
noncomputable section

namespace Terminal.HalfSquare

theorem pl_cone (e : Rim ≃ₜ Rim) {k : Plane → Plane}
    (eq : ∀ x : Rim, k x.val = (e x).val) :
    ∃ E : Box ≃ₜ Box, (∀ x : Rim, E (edge x) = edge (e x)) ∧
      (Form (range rim) k → ∃ K : Plane → Plane, (∀ x : Box, K x.val = (E x).val) ∧
        Form slab K) := by
  have im (x : Rim) : x.val ∈ range rim := by
    obtain ⟨s,rfl⟩ := square.surjective x
    exact mem_range_self (f := rim) s
  have cont : ContinuousOn k (range rim) := by
    rw [show range rim = sphere (0 : Plane) 1 from
      Set.Subset.antisymm (by rintro _ ⟨s,rfl⟩; exact (square s).property)
        (fun x hx => im ⟨x,hx⟩)]
    apply continuousOn_iff_continuous_restrict.mpr
    exact e.continuous.subtype_val.congr (fun x => (eq x).symm)
  have inj : InjOn k (range rim) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ h
    have d := (eq (square s)).symm.trans (h.trans (eq (square t)))
    exact congrArg Subtype.val (e.injective (Subtype.ext d))
  have into : MapsTo k (range rim) (range rim) := by
    rintro _ ⟨s,rfl⟩
    exact (eq (square s)).symm ▸ im (e (square s))
  obtain ⟨K,cK,iK,nK,bK,rK⟩ := extend_rim_map cont inj into
  have zK : K 0 = 0 := norm_eq_zero.mp ((nK 0).trans norm_zero)
  have onto : Surjective K := by
    intro y
    by_cases h : y = 0
    · exact ⟨0,zK.trans h.symm⟩
    have hy := norm_pos_iff.mpr h
    let t : Rim := square (angle y hy)
    let x := e.symm t
    have n : ‖‖y‖ • x.val‖ = ‖y‖ := by
      have u : ‖x.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using x.property
      rw [norm_smul_of_nonneg hy.le,u,mul_one]
    refine ⟨‖y‖ • x.val,?_⟩
    rw [rK _ (n.symm ▸ hy),n,inv_smul_smul₀ hy.ne',eq,show e x = t from e.apply_symm_apply t]
    change ‖y‖ • rim (angle y hy) = y
    rw [rim_angle,smul_inv_smul₀ hy.ne']
  let f : Box → Box := fun x => ⟨K x.val,by
    simpa only [mem_closedBall,dist_zero_right,nK] using x.property⟩
  have cf : Continuous f := (cK.comp continuous_subtype_val).subtype_mk _
  have bf : Bijective f := by
    refine ⟨fun x y h => Subtype.ext (iK (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx⟩ := onto y.val
    have b : x ∈ closedBall (0 : Plane) 1 := by
      have h : ‖y.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using y.property
      rw [mem_closedBall,dist_zero_right,← nK,hx]
      exact h
    exact ⟨⟨x,b⟩,Subtype.ext hx⟩
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bf) cf
  exact ⟨E,fun x => Subtype.ext ((bK (im x)).trans (eq x)),fun h =>
    ⟨K,fun _ => rfl,cone_affine h zK rK⟩⟩

end Terminal.HalfSquare
end
end WeakSakuma
end
