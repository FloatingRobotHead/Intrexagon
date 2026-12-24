module

public import Exterior

@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial Metric Function
noncomputable section

variable {F : Domain → R3} {R : ℝ}

theorem tube_closure : closure OpenTube = Tube := by
  have h : OpenTube = (univ : Set T) ×ˢ ball (0 : ℝ × ℝ) 1 := by
    ext x
    simp [OpenTube,mem_ball]
  rw [h,closure_prod_eq,closure_univ,closure_ball _ one_ne_zero]
  ext x
  simp [Tube,mem_closedBall]

theorem interior_exterior (cf : Continuous F) (R : ℝ) :
    interior (exterior F R) = inside F R := by
  have ht : closure (F '' OpenTube) = F '' Tube := by
    refine Set.Subset.antisymm (closure_minimal (image_mono ?_) (compact_tube.image cf).isClosed) ?_
    · exact fun p h => (show ‖p.2‖ < 1 from h).le
    rw [← tube_closure]
    exact image_closure_subset_closure_image cf
  change interior (closedBall (0:R3) R ∩ (F '' OpenTube)ᶜ) = _
  rw [interior_inter,interior_closedBall',interior_compl,ht]
  rfl

namespace Presentation

variable (P : Presentation F R) {X : Type} [TopologicalSpace X]

theorem euclidean (cf : Continuous F) : IsLocalHomeomorphOn P.e P.openPart := by
  intro x hx
  let e := P.emb.toHomeomorph
  have mem : (e x).val ∈ interior (range P.e) := by
    change P.e x ∈ interior (range P.e)
    rw [P.image,interior_exterior cf]
    exact hx
  have sec (y) : P.e (e.symm y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  have loc : IsLocallyInjective P.e :=
    fun _ => ⟨univ,isOpen_univ,mem_univ _,P.emb.injective.injOn⟩
  have h := chart_at_section P.emb.continuous loc e.symm.continuous sec (e x) mem
  rw [e.symm_apply_apply] at h
  exact h

theorem local_projection (cf : Continuous F) (q : X → ↥P.K.points) :
    IsLocalHomeomorphOn (P.e ∘ q) (regularPart q P.openPart) :=
  (P.euclidean cf).comp (fun _ h => h.2) (fun _ h => h.1)

end Presentation
end
end WeakSakuma
end
