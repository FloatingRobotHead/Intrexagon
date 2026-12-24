module

public import Intrexagon.BankModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}
open WeakSakuma WeakSakuma.Puncture Poly
open scoped OnePoint

abbrev box := closedBall (0:R3) 1
abbrev core := ball (0:R3) 1
abbrev base := capAt (0:R3) 1
abbrev equator := rimAt (0:R3) 1
def Standard (S : Set X) : Prop := ∃ H : World ≃ₜ X, H '' equator = S

theorem Split.unique (p : Split S U V) (q : Split S I O) (m : (U ∩ I).Nonempty) :
    U = I ∧ V = O := by
  have e := (q.fills p.left.connected p.miss m).antisymm
    (p.fills q.left.connected q.miss (inter_comm _ _ ▸ m))
  exact ⟨e,compl_injective (p.opposite.symm.trans (by rw [e,q.opposite]))⟩

theorem Standard.split (p : Standard S) : ∃ U V, Split S U V := by
  obtain ⟨H,rfl⟩ := p
  exact ⟨_,_,(model (0:R3)).image H⟩

theorem Standard.at_point (p : Standard S) (m : x ∉ S) : ∃ U V, Split S U V ∧ x ∈ U := by
  obtain ⟨U,V,h⟩ := p.split
  rcases h.out m with i|i
  · exact ⟨U,V,h,i⟩
  exact ⟨V,U,h.swap,i⟩

theorem Standard.orient (p : Standard S) (q : Split S U V) :
    ∃ H : World ≃ₜ X, H '' equator = S ∧ H '' base = U := by
  obtain ⟨H,rfl⟩ := p
  have h := (model (0:R3)).image H
  have a := h.miss
  have b : H ↑(0:R3) ∈ H '' base :=
    mem_image_of_mem H (mem_image_of_mem OnePoint.some (mem_ball_self one_pos))
  rcases q.out (disjoint_left.mp a b) with i|i
  · exact ⟨H,rfl,(h.unique q ⟨_,b,i⟩).1⟩
  refine ⟨(involution (0:R3)).trans H,?_,?_⟩
  · change (H ∘ involution (0:R3)) '' _ = _
    rw [image_comp,(inversion_fixes _).image_eq,image_id]
  change (H ∘ involution (0:R3)) '' _ = _
  rw [image_comp,inversion_swaps]
  exact (h.unique q.swap ⟨_,b,i⟩).2

theorem Standard.map (p : Standard S) (H : X ≃ₜ Y) : Standard (H '' S) := by
  obtain ⟨F,rfl⟩ := p
  exact ⟨F.trans H,image_comp H F equator⟩

theorem standard_round {M : Set R3} (p : Round M) : Standard (OnePoint.some '' M) := by
  obtain ⟨f,k⟩ := p
  obtain ⟨H,t⟩ := k.ball
  have eq : H '' (OnePoint.some '' M) = equator := by
    rw [← k.eq,image_image,image_image]
    exact image_congr t
  exact ⟨H.symm,by rw [← eq,image_image]; simp only [H.symm_apply_apply,image_id']⟩

theorem Standard.chart (p : Standard S) (q : Split S U V) :
    ∃ f : R3 → X, Fit f box (closure U) ∧ Fit f cube S ∧ Fit f core U := by
  obtain ⟨H,m,n⟩ := p.orient q
  let f := H ∘ (OnePoint.some : R3 → World)
  have a := H.continuous.comp OnePoint.continuous_coe
  have b := H.injective.comp OnePoint.coe_injective
  have k : f '' box = closure U := by
    rw [← n,← H.image_closure,compact_ball _ zero_lt_one]
    exact image_comp _ _ _
  have t (D : Set R3) : Fit f D (f '' D) := Fit.inclusion a.continuousOn b.injOn
  exact ⟨f,k ▸ t _,(show f '' cube = S from (image_comp _ _ _).trans m) ▸ t _,
    (show f '' core = U from (image_comp _ _ _).trans n) ▸ t _⟩

theorem solid_complement {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) {r : ℝ} (p : 0 < r) :
    IsPreconnected (capAt x r)ᶜ := by
  have h : (capAt x r)ᶜ = (involution x) '' (OnePoint.some '' closedBall x r⁻¹) := by
    ext z
    rw [show involution x '' (OnePoint.some '' closedBall x r⁻¹) =
      (involution x).symm ⁻¹' (OnePoint.some '' closedBall x r⁻¹)
      from congrFun (involution x).symm.image_symm _]
    change z ∉ capAt x r ↔ swap x z ∈ OnePoint.some '' closedBall x r⁻¹
    induction z using OnePoint.rec with
    | infty =>
      change _ ↔ (↑x : OnePoint E) ∈ _
      simp [capAt,p.le]
    | coe z =>
      rcases eq_or_ne z x with rfl|n
      · simp [capAt,p,swap_self]
      rw [capAt,OnePoint.coe_injective.mem_set_image,mem_ball,not_lt,swap_of_ne n,
        OnePoint.coe_injective.mem_set_image,mem_closedBall,dist_invAt,
        inv_le_inv₀ (dist_pos.mpr n) p]
  rw [h]
  exact ((convex_closedBall _ _).isPreconnected.image _
    OnePoint.continuous_coe.continuousOn).image _ (involution x).continuous.continuousOn

end
end Tame.Banks

end
